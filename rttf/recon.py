#!/usr/bin/env python3
"""
Разведка структуры rttf.ru перед написанием парсера.

Запуск (нужен только Python 3.9+, сторонние библиотеки не нужны):
    python recon.py
    python recon.py --max-pages 120 --delay 2

Скрипт:
  * скачивает стартовые страницы (главная, robots.txt, sitemap, игроки, турниры, профиль);
  * обходит сайт в ширину до глубины 2, беря по ОДНОЙ странице на каждый
    новый шаблон URL (например /players/{n}, /tournaments/{n}-{slug}, ?page=);
  * разбирает формы и выпадающие списки (ищет фильтр по стране/городу и ID
    городов Казахстана), таблицы, пагинацию, подключённые JS и AJAX-эндпоинты;
  * отмечает признаки антибота (DDoS-Guard, Cloudflare, капча, 429/503);
  * складывает всё в папку rttf_recon_<время>/ и архив rttf_recon_<время>.zip.

Пришлите получившийся zip обратно — по нему будет написан парсер.
Скорость: 1 запрос в 1.5 с по умолчанию, суммарно около 2-3 минут.
"""
from __future__ import annotations

import argparse
import gzip
import http.cookiejar
import json
import re
import shutil
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zlib
from collections import Counter, deque
from datetime import datetime
from html.parser import HTMLParser
from pathlib import Path

DEFAULT_BASE = "https://rttf.ru"

SEEDS = [
    "/",
    "/robots.txt",
    "/sitemap.xml",
    "/players/",
    "/players/?rat_from=300&rat_to=400&sex_f=1",
    "/players/103997",
    "/tournaments/",
    "/tournaments/234031-voskresnyj-otkrytyj-turnir",
    "/tournaments/146758",
    "/ratings/",
    "/cities/",
]

KZ_WORDS = [
    "Казахстан", "Алматы", "Алма-Ата", "Астана", "Нур-Султан", "Шымкент",
    "Караганда", "Актобе", "Тараз", "Павлодар", "Усть-Каменогорск", "Семей",
    "Атырау", "Костанай", "Кызылорда", "Уральск", "Петропавловск", "Актау",
    "Темиртау", "Туркестан", "Кокшетау", "Талдыкорган", "Экибастуз",
]

ANTIBOT_MARKERS = {
    "ddos-guard": re.compile(r"ddos-guard|__ddg", re.I),
    "cloudflare": re.compile(r"cloudflare|cf-chl|__cf_bm|cf-ray", re.I),
    "captcha": re.compile(r"captcha|smartcaptcha|recaptcha|hcaptcha", re.I),
    "qrator": re.compile(r"qrator", re.I),
    "js-challenge": re.compile(r"checking your browser|проверка браузера|enable javascript", re.I),
}

AJAX_PATTERNS = [
    re.compile(r"""(?:fetch|axios(?:\.\w+)?|\$\.(?:ajax|get|post|getJSON))\s*\(\s*[`'"]([^`'"]+)[`'"]"""),
    re.compile(r"""url\s*:\s*[`'"]([^`'"]+)[`'"]"""),
    re.compile(r"""[`'"](/(?:api|ajax|json|data|search)[^`'"\s]*)[`'"]""", re.I),
    re.compile(r"""[`'"]([^`'"\s]+\.json(?:\?[^`'"\s]*)?)[`'"]"""),
]

SKIP_EXT = re.compile(
    r"\.(?:css|js|png|jpe?g|gif|svg|webp|ico|woff2?|ttf|eot|pdf|zip|mp4|mp3|xlsx?|docx?)(?:\?|$)", re.I
)
SKIP_PATH = re.compile(r"/(?:logout|login|signin|signup|register|auth|password|cart|admin)\b", re.I)

UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
)


# ---------------------------------------------------------------- HTML-разбор
class PageParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.title = ""
        self.links: list[tuple[str, str]] = []
        self.scripts_src: list[str] = []
        self.inline_js: list[str] = []
        self.forms: list[dict] = []
        self.tables: list[dict] = []
        self.data_attrs: Counter = Counter()

        self._in_title = False
        self._in_script = False
        self._script_buf: list[str] = []
        self._a_href: str | None = None
        self._a_text: list[str] = []
        self._form: dict | None = None
        self._select: dict | None = None
        self._option: dict | None = None
        self._table_stack: list[dict] = []
        self._cell: list[str] | None = None
        self._row: list[str] | None = None
        self._row_is_head = False
        self._row_th = 0
        self._row_td = 0

    # --- теги
    def handle_starttag(self, tag, attrs):
        a = {k: (v or "") for k, v in attrs}
        for k in a:
            if k.startswith("data-"):
                self.data_attrs[k] += 1
        if tag == "title":
            self._in_title = True
        elif tag == "a" and a.get("href"):
            self._a_href = a["href"]
            self._a_text = []
        elif tag == "script":
            if a.get("src"):
                self.scripts_src.append(a["src"])
            else:
                self._in_script = True
                self._script_buf = []
        elif tag == "form":
            self._form = {
                "action": a.get("action", ""),
                "method": a.get("method", "get").lower(),
                "id": a.get("id", ""),
                "class": a.get("class", ""),
                "fields": [],
            }
        elif tag in ("input", "textarea") and a.get("name"):
            field = {
                "tag": tag, "name": a["name"], "type": a.get("type", "text"),
                "value": a.get("value", "")[:200], "placeholder": a.get("placeholder", ""),
            }
            for k in ("data-url", "data-source", "data-autocomplete", "list"):
                if a.get(k):
                    field[k] = a[k]
            self._add_field(field)
        elif tag == "select":
            self._select = {"tag": "select", "name": a.get("name", ""), "id": a.get("id", ""), "options": []}
            for k in ("data-url", "data-source", "data-ajax--url"):
                if a.get(k):
                    self._select[k] = a[k]
        elif tag == "option" and self._select is not None:
            self._option = {"value": a.get("value"), "text": ""}
        elif tag == "table":
            self._table_stack.append({
                "id": a.get("id", ""), "class": a.get("class", ""),
                "head": [], "rows": 0, "sample_rows": [],
            })
        elif tag == "thead":
            self._row_is_head = True
        elif tag == "tr" and self._table_stack:
            self._row = []
            self._row_th = 0
            self._row_td = 0
        elif tag in ("td", "th") and self._row is not None:
            self._cell = []
            if tag == "th":
                self._row_th += 1
            else:
                self._row_td += 1

    def handle_endtag(self, tag):
        if tag == "title":
            self._in_title = False
        elif tag == "a" and self._a_href is not None:
            self.links.append((self._a_href, " ".join("".join(self._a_text).split())[:80]))
            self._a_href = None
        elif tag == "script" and self._in_script:
            self.inline_js.append("".join(self._script_buf))
            self._in_script = False
        elif tag == "option" and self._option is not None and self._select is not None:
            self._option["text"] = " ".join(self._option["text"].split())
            if self._option["value"] is None:
                self._option["value"] = self._option["text"]
            self._select["options"].append(self._option)
            self._option = None
        elif tag == "select" and self._select is not None:
            self._add_field(self._select)
            self._select = None
        elif tag == "form" and self._form is not None:
            self.forms.append(self._form)
            self._form = None
        elif tag in ("td", "th") and self._cell is not None and self._row is not None:
            self._row.append(" ".join("".join(self._cell).split())[:120])
            self._cell = None
        elif tag == "tr" and self._row is not None and self._table_stack:
            t = self._table_stack[-1]
            if self._row_is_head or (not t["head"] and t["rows"] == 0 and self._row_th and not self._row_td):
                t["head"] = self._row
            else:
                t["rows"] += 1
                if len(t["sample_rows"]) < 3:
                    t["sample_rows"].append(self._row)
            self._row = None
        elif tag == "thead":
            self._row_is_head = False
        elif tag == "table" and self._table_stack:
            self.tables.append(self._table_stack.pop())

    def handle_data(self, data):
        if self._in_title:
            self.title += data
        if self._in_script:
            self._script_buf.append(data)
        if self._a_href is not None:
            self._a_text.append(data)
        if self._option is not None:
            self._option["text"] += data
        if self._cell is not None:
            self._cell.append(data)

    def _add_field(self, field):
        if self._form is not None:
            self._form["fields"].append(field)
        else:
            # поле вне <form> (фильтры на JS) — тоже нужно
            self.forms.append({"action": "(вне form)", "method": "", "id": "", "class": "", "fields": [field]})


# ---------------------------------------------------------------- утилиты
def url_pattern(url: str) -> str:
    p = urllib.parse.urlsplit(url)
    segs = []
    for s in p.path.split("/"):
        if re.fullmatch(r"\d+", s):
            segs.append("{n}")
        elif re.fullmatch(r"\d+-[\w-]+", s):
            segs.append("{n}-{slug}")
        else:
            segs.append(s)
    path = "/".join(segs) or "/"
    keys = sorted(k for k, _ in urllib.parse.parse_qsl(p.query, keep_blank_values=True))
    return path + ("?" + "&".join(keys) if keys else "")


def safe_name(url: str) -> str:
    p = urllib.parse.urlsplit(url)
    s = (p.path + ("_" + p.query if p.query else "")).strip("/") or "index"
    s = re.sub(r"[^\w.-]+", "_", s)[:150]
    return s


def decode_body(raw: bytes, headers) -> str:
    enc = (headers.get("Content-Encoding") or "").lower()
    try:
        if enc == "gzip":
            raw = gzip.decompress(raw)
        elif enc == "deflate":
            raw = zlib.decompress(raw)
    except Exception:
        pass
    ctype = headers.get("Content-Type") or ""
    m = re.search(r"charset=([\w-]+)", ctype, re.I)
    charsets = [m.group(1)] if m else []
    m2 = re.search(rb"<meta[^>]+charset=[\"']?([\w-]+)", raw[:4000], re.I)
    if m2:
        charsets.append(m2.group(1).decode("ascii", "ignore"))
    charsets += ["utf-8", "cp1251"]
    for cs in charsets:
        try:
            return raw.decode(cs)
        except (LookupError, UnicodeDecodeError):
            continue
    return raw.decode("utf-8", "replace")


class Fetcher:
    def __init__(self, delay: float, timeout: float) -> None:
        self.delay = delay
        self.timeout = timeout
        self.cj = http.cookiejar.CookieJar()
        self.opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(self.cj))
        self._last = 0.0
        self.count = 0

    def get(self, url: str, referer: str | None = None) -> dict:
        wait = self.delay - (time.monotonic() - self._last)
        if wait > 0:
            time.sleep(wait)
        headers = {
            "User-Agent": UA,
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.5",
            "Accept-Encoding": "gzip, deflate",
        }
        if referer:
            headers["Referer"] = referer
        req = urllib.request.Request(url, headers=headers)
        t0 = time.monotonic()
        res = {"url": url, "status": None, "final_url": url, "headers": {}, "body": "", "error": None}
        try:
            with self.opener.open(req, timeout=self.timeout) as r:
                res["status"] = r.status
                res["final_url"] = r.geturl()
                res["headers"] = dict(r.headers.items())
                res["body"] = decode_body(r.read(), r.headers)
        except urllib.error.HTTPError as e:
            res["status"] = e.code
            res["headers"] = dict(e.headers.items()) if e.headers else {}
            try:
                res["body"] = decode_body(e.read(), e.headers)
            except Exception:
                pass
        except Exception as e:  # noqa: BLE001
            res["error"] = f"{type(e).__name__}: {e}"
        res["elapsed_ms"] = int((time.monotonic() - t0) * 1000)
        self._last = time.monotonic()
        self.count += 1
        return res


def is_internal(url: str, host: str) -> bool:
    h = urllib.parse.urlsplit(url).hostname or ""
    return h == host or h.endswith("." + host)


def analyse(res: dict, host: str) -> dict:
    body = res["body"] or ""
    info: dict = {
        "url": res["url"],
        "final_url": res["final_url"],
        "status": res["status"],
        "error": res["error"],
        "elapsed_ms": res.get("elapsed_ms"),
        "size": len(body),
        "content_type": res["headers"].get("Content-Type", ""),
        "headers": {k: v for k, v in res["headers"].items() if k.lower() in (
            "server", "content-type", "cache-control", "retry-after", "x-ratelimit-limit",
            "x-ratelimit-remaining", "set-cookie", "cf-ray", "x-powered-by", "x-frame-options",
            "last-modified", "etag", "vary")},
        "antibot": [k for k, rx in ANTIBOT_MARKERS.items()
                    if rx.search(body[:20000]) or rx.search(json.dumps(res["headers"]))],
        "kz_mentions": {w: body.count(w) for w in KZ_WORDS if w in body},
    }
    if "html" not in info["content_type"].lower() and not body.lstrip().startswith("<"):
        return info

    pp = PageParser()
    try:
        pp.feed(body)
    except Exception as e:  # noqa: BLE001
        info["parse_error"] = str(e)

    info["title"] = " ".join(pp.title.split())
    abs_links = []
    for href, text in pp.links:
        if href.startswith(("javascript:", "mailto:", "tel:", "#")):
            continue
        u = urllib.parse.urljoin(res["final_url"], href).split("#")[0]
        abs_links.append((u, text))
    internal = [(u, t) for u, t in abs_links if is_internal(u, host)]
    info["links_total"] = len(abs_links)
    info["link_patterns"] = Counter(url_pattern(u) for u, _ in internal).most_common(60)
    info["link_examples"] = {}
    for u, t in internal:
        pat = url_pattern(u)
        if pat not in info["link_examples"]:
            info["link_examples"][pat] = [u, t]
    info["pagination"] = sorted({u for u, t in internal
                                 if re.search(r"[?&](page|p|start|offset|from)=\d+|/page/\d+", u)})[:20]
    info["external_hosts"] = Counter(urllib.parse.urlsplit(u).hostname for u, _ in abs_links
                                     if not is_internal(u, host)).most_common(15)

    forms = []
    for f in pp.forms:
        ff = dict(f)
        ff["fields"] = []
        for fld in f["fields"]:
            fld = dict(fld)
            if fld.get("tag") == "select":
                opts = fld["options"]
                fld["options_count"] = len(opts)
                fld["kz_options"] = [o for o in opts if any(w in o["text"] for w in KZ_WORDS)]
                fld["options"] = opts[:40]
            ff["fields"].append(fld)
        forms.append(ff)
    info["forms"] = forms
    info["tables"] = pp.tables[:15]
    info["scripts_src"] = pp.scripts_src
    info["data_attrs"] = pp.data_attrs.most_common(30)
    info["ajax_candidates"] = sorted(set(find_ajax("\n".join(pp.inline_js))))[:60]
    info["_internal_links"] = [u for u, _ in internal]
    return info


def find_ajax(js: str) -> list[str]:
    out = []
    for rx in AJAX_PATTERNS:
        for m in rx.finditer(js):
            v = m.group(1)
            if len(v) < 200 and not v.startswith(("http://www.w3.org", "data:")):
                out.append(v)
    return out


def parse_robots(text: str) -> dict:
    rules: dict = {"disallow": [], "allow": [], "crawl_delay": None, "sitemaps": []}
    agent_all = False
    for line in text.splitlines():
        line = line.split("#")[0].strip()
        if ":" not in line:
            continue
        k, v = (s.strip() for s in line.split(":", 1))
        k = k.lower()
        if k == "user-agent":
            agent_all = v == "*"
        elif k == "sitemap":
            rules["sitemaps"].append(v)
        elif agent_all and k == "disallow" and v:
            rules["disallow"].append(v)
        elif agent_all and k == "allow" and v:
            rules["allow"].append(v)
        elif agent_all and k == "crawl-delay":
            rules["crawl_delay"] = v
    return rules


# ---------------------------------------------------------------- отчёт
def write_markdown(out: Path, meta: dict, pages: list[dict], js_findings: dict) -> None:
    L = []
    L.append(f"# Разведка {meta['base']} — {meta['started']}\n")
    L.append(f"Запросов: {meta['requests']}, длительность: {meta['duration_s']} с\n")

    L.append("## Статусы\n")
    for p in pages:
        flag = " ⚠ " + ",".join(p["antibot"]) if p.get("antibot") else ""
        err = f" ERROR {p['error']}" if p.get("error") else ""
        L.append(f"- `{p['status']}` {p['url']} — {p.get('title', '')[:70]}{flag}{err}")
    L.append("")

    if meta.get("robots"):
        L.append("## robots.txt\n```json\n" + json.dumps(meta["robots"], ensure_ascii=False, indent=2) + "\n```\n")

    L.append("## Шаблоны внутренних ссылок (все страницы)\n")
    for pat, n in meta["all_patterns"][:80]:
        ex = meta["pattern_examples"].get(pat, ["", ""])
        L.append(f"- `{pat}` ×{n} — {ex[0]}  «{ex[1]}»")
    L.append("")

    L.append("## Формы и фильтры\n")
    seen = set()
    for p in pages:
        for f in p.get("forms", []):
            key = json.dumps([f["action"], [x.get("name") for x in f["fields"]]], ensure_ascii=False)
            if key in seen:
                continue
            seen.add(key)
            L.append(f"### {p['url']}  → action=`{f['action']}` method=`{f['method']}`")
            for fld in f["fields"]:
                if fld.get("tag") == "select":
                    L.append(f"- select `{fld['name']}` (id={fld.get('id')}) опций: {fld['options_count']}"
                             + (f", data-url={fld.get('data-url') or fld.get('data-ajax--url')}"
                                if fld.get('data-url') or fld.get('data-ajax--url') else ""))
                    if fld["kz_options"]:
                        L.append("  - **Казахстан:** " + "; ".join(
                            f"{o['text']}={o['value']}" for o in fld["kz_options"][:60]))
                    else:
                        L.append("  - первые опции: " + "; ".join(
                            f"{o['text']}={o['value']}" for o in fld["options"][:12]))
                else:
                    extra = {k: v for k, v in fld.items() if k.startswith("data-") or k == "list"}
                    L.append(f"- {fld['tag']} `{fld['name']}` type={fld.get('type')} {extra or ''}")
            L.append("")

    L.append("## Таблицы\n")
    for p in pages:
        for t in p.get("tables", []):
            if t["rows"] == 0:
                continue
            L.append(f"- {p['url']} table#{t['id']}.{t['class']} строк={t['rows']}")
            if t["head"]:
                L.append(f"  - заголовок: {t['head']}")
            for r in t["sample_rows"][:2]:
                L.append(f"  - пример: {r}")
    L.append("")

    L.append("## Пагинация\n")
    for p in pages:
        if p.get("pagination"):
            L.append(f"- {p['url']}: " + ", ".join(p["pagination"][:6]))
    L.append("")

    L.append("## AJAX / JSON кандидаты\n")
    for p in pages:
        if p.get("ajax_candidates"):
            L.append(f"- inline @ {p['url']}: " + ", ".join(f"`{a}`" for a in p["ajax_candidates"][:25]))
    for src, found in js_findings.items():
        if found:
            L.append(f"- {src}: " + ", ".join(f"`{a}`" for a in found[:40]))
    L.append("")

    L.append("## Упоминания Казахстана\n")
    for p in pages:
        if p.get("kz_mentions"):
            L.append(f"- {p['url']}: {p['kz_mentions']}")
    L.append("")
    (out / "summary.md").write_text("\n".join(L), encoding="utf-8")


# ---------------------------------------------------------------- main
def main() -> int:
    ap = argparse.ArgumentParser(description="Разведка структуры rttf.ru")
    ap.add_argument("--base", default=DEFAULT_BASE)
    ap.add_argument("--max-pages", type=int, default=80, help="лимит HTML-страниц (по умолчанию 80)")
    ap.add_argument("--max-js", type=int, default=12, help="сколько внешних JS-файлов сайта скачать")
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--delay", type=float, default=1.5, help="пауза между запросами, с")
    ap.add_argument("--timeout", type=float, default=30)
    ap.add_argument("--out", default=".")
    args = ap.parse_args()

    base = args.base.rstrip("/")
    host = urllib.parse.urlsplit(base).hostname or ""
    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    out = Path(args.out) / f"rttf_recon_{stamp}"
    (out / "pages").mkdir(parents=True)
    (out / "js").mkdir()

    f = Fetcher(args.delay, args.timeout)
    t_start = time.monotonic()
    meta: dict = {"base": base, "started": stamp, "python": sys.version.split()[0]}

    # robots.txt — уважаем Disallow
    robots = {"disallow": [], "allow": []}
    r = f.get(base + "/robots.txt")
    if r["status"] == 200 and r["body"] and "<html" not in r["body"][:500].lower():
        robots = parse_robots(r["body"])
        (out / "pages" / "robots.txt").write_text(r["body"], encoding="utf-8")
    meta["robots"] = robots

    def allowed(u: str) -> bool:
        path = urllib.parse.urlsplit(u).path or "/"
        for a in robots.get("allow", []):
            if path.startswith(a):
                return True
        return not any(path.startswith(d) for d in robots.get("disallow", []) if d != "/")

    queue: deque = deque((base + s, 0, None) for s in SEEDS if s != "/robots.txt")
    seen_urls: set[str] = {base + "/robots.txt"}
    seen_patterns: Counter = Counter()
    pages: list[dict] = []
    all_patterns: Counter = Counter()
    pattern_examples: dict = {}
    script_srcs: dict[str, str] = {}
    consecutive_fail = 0

    print(f"[recon] {base}  лимит {args.max_pages} страниц, пауза {args.delay} с", flush=True)
    while queue and len(pages) < args.max_pages:
        url, depth, ref = queue.popleft()
        if url in seen_urls:
            continue
        seen_urls.add(url)
        pat = url_pattern(url)
        is_seed = depth == 0
        # не больше 2 образцов на шаблон (для сидов — без ограничения)
        if not is_seed and seen_patterns[pat] >= 2:
            continue
        if not allowed(url):
            print(f"  skip (robots) {url}")
            continue
        seen_patterns[pat] += 1

        res = f.get(url, referer=ref)
        info = analyse(res, host)
        info["depth"] = depth
        info["pattern"] = pat
        status = res["status"]
        print(f"  [{len(pages)+1:3}] {status} {res.get('elapsed_ms')}ms {url}"
              + (f"  !! {','.join(info['antibot'])}" if info["antibot"] else "")
              + (f"  ERR {res['error']}" if res["error"] else ""), flush=True)

        if res["body"]:
            ext = ".xml" if url.endswith(".xml") else ".html"
            (out / "pages" / (safe_name(url) + ext)).write_text(res["body"], encoding="utf-8")

        internal = info.pop("_internal_links", [])
        pages.append(info)

        if status in (403, 429, 503) or res["error"]:
            consecutive_fail += 1
            if status == 429 or consecutive_fail >= 5:
                ra = res["headers"].get("Retry-After")
                print(f"[recon] сайт отвечает {status}/{res['error']} — останавливаюсь (Retry-After={ra})")
                meta["stopped_reason"] = f"{status} {res['error']} Retry-After={ra}"
                break
            continue
        consecutive_fail = 0

        for p in info.get("link_patterns", []):
            all_patterns[p[0]] += p[1]
        for k, v in info.get("link_examples", {}).items():
            pattern_examples.setdefault(k, v)
        for s in info.get("scripts_src", []):
            su = urllib.parse.urljoin(res["final_url"], s)
            if is_internal(su, host):
                script_srcs.setdefault(su, url)

        if depth < args.depth:
            for u in internal:
                if u in seen_urls or SKIP_EXT.search(u) or SKIP_PATH.search(u):
                    continue
                if seen_patterns[url_pattern(u)] >= 2:
                    continue
                queue.append((u, depth + 1, url))

    # внешние JS сайта — ищем AJAX-эндпоинты
    js_findings: dict[str, list[str]] = {}
    for su in list(script_srcs)[: args.max_js]:
        r = f.get(su, referer=script_srcs[su])
        print(f"  [js ] {r['status']} {su}", flush=True)
        if r["body"]:
            (out / "js" / (safe_name(su)[-120:])).write_text(r["body"], encoding="utf-8")
            js_findings[su] = sorted(set(find_ajax(r["body"])))

    meta["requests"] = f.count
    meta["duration_s"] = int(time.monotonic() - t_start)
    meta["all_patterns"] = all_patterns.most_common(200)
    meta["pattern_examples"] = pattern_examples
    meta["cookies"] = [{"name": c.name, "domain": c.domain} for c in f.cj]

    (out / "summary.json").write_text(
        json.dumps({"meta": meta, "pages": pages, "js_findings": js_findings},
                   ensure_ascii=False, indent=2), encoding="utf-8")
    write_markdown(out, meta, pages, js_findings)

    archive = shutil.make_archive(str(out), "zip", root_dir=out.parent, base_dir=out.name)
    ok = sum(1 for p in pages if p["status"] == 200)
    print(f"\n[recon] готово: {ok}/{len(pages)} страниц с кодом 200, запросов {f.count}")
    print(f"[recon] отчёт:  {out / 'summary.md'}")
    print(f"[recon] архив:  {archive}   ← пришлите этот файл")
    return 0 if ok else 2


if __name__ == "__main__":
    sys.exit(main())
