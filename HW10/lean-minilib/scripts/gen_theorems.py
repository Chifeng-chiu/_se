#!/usr/bin/env python3
"""從 Minilib/*.lean 產生 doc/theorems.md（定理總覽）。

用法：
  python3 scripts/gen_theorems.py          # 重寫 doc/theorems.md
  python3 scripts/gen_theorems.py --check  # 檔案過期則以非零碼結束（CI 用）

規則：依 Minilib.lean 的 import 順序列出模組；檔頭 `# 標題` 當章名，
`/-! ## …` 與 `/-! ### …` 當小節；每個 theorem／def／class／structure／instance
取其前一個 docstring 的第一行當說明。docstring 含 `**` 的視為招牌，名稱加粗。
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "doc" / "theorems.md"

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?"
    r"(theorem|def|abbrev|class|structure|instance|axiom)\s+([^\s:({\[]+)?")
SECTION = re.compile(r"^/-!\s*(#{2,3})\s*(.+?)\s*(?:-/)?$")


def imports(path):
    for line in path.read_text().splitlines():
        m = re.match(r"import (Minilib\.\w+)", line)
        if m:
            yield m.group(1)


def modules():
    """依 Minilib.lean 的 import 順序；只匯入其他模組的彙總檔（如 Calculus）就地展開。"""
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        path = ROOT / (name.replace(".", "/") + ".lean")
        if any(DECL.match(l) for l in path.read_text().splitlines()):
            yield name, path
        else:
            for sub in imports(path):
                yield from visit(sub)

    for name in imports(ROOT / "Minilib.lean"):
        yield from visit(name)


def clean(doc):
    doc = " ".join(doc.split())
    doc = doc.replace("|", "\\|")
    return doc


def parse(path):
    lines = path.read_text().splitlines()
    title, sections, cur = None, [], ["", []]
    sections.append(cur)
    doc, in_doc, ns = None, False, []
    for line in lines:
        s = line.strip()
        if title is None and s.startswith("# "):
            title = s[2:]
            continue
        if in_doc:
            doc_buf.append(s)
            if s.endswith("-/"):
                in_doc = False
                doc = " ".join(doc_buf)[3:-2].strip()
            continue
        if s.startswith("/--"):
            doc_buf = [s]
            if s.endswith("-/") and len(s) > 5:
                doc = s[3:-2].strip()
            else:
                in_doc = True
            continue
        m = SECTION.match(s)
        if m:
            cur = [m.group(2), []]
            sections.append(cur)
            continue
        m = re.match(r"^namespace (\S+)", s)
        if m:
            ns.append(m.group(1)); continue
        m = re.match(r"^end (\S+)", s)
        if m and ns and ns[-1] == m.group(1):
            ns.pop(); continue
        m = DECL.match(line)
        if m and not line.startswith(" "):
            kind, name = m.group(1), m.group(2) or "—"
            kind = "def" if kind == "abbrev" else kind
            full = ".".join([n for n in ns if n != "Minilib"] + [name]) if name != "—" else name
            cur[1].append((kind, full, doc))
            doc = None
            continue
        if s and not s.startswith("--"):
            # 宣告以外的內容出現時，清掉懸空的 docstring
            if not s.startswith("@["):
                doc = None if not DECL.match(line) else doc
    return title or path.stem, [s for s in sections if s[1]]


KIND = {"theorem": "定理", "def": "定義", "class": "類別",
        "structure": "結構", "instance": "實例", "axiom": "**公理**"}


def render():
    out = ["# minilib 定理總覽", "",
           "> 本檔由 `scripts/gen_theorems.py` 從原始碼自動產生，**請勿手改**；",
           "> 改了定理或 docstring 後執行 `python3 scripts/gen_theorems.py`。",
           "> CI 會檢查本檔是否與原始碼同步。", "",
           "每個名字都可用 `#print axioms Minilib.<名稱>` 稽核公理依賴；",
           "各層公理見 [`axioms.md`](axioms.md)。**粗體**＝docstring 標為招牌的結果。", ""]
    total = {k: 0 for k in KIND}
    body = []
    toc = []
    for i, (mod, path) in enumerate(modules(), 1):
        title, sections = parse(path)
        n = sum(len(s[1]) for s in sections)
        anchor_title = f"{i}. {mod}"
        toc.append(f"| {i} | [`{mod}`](../{path.relative_to(ROOT)}) | {n} |")
        body += ["---", "", f"## {anchor_title}", ""]
        for sec, decls in sections:
            if sec:
                body += [f"### {sec}", ""]
            body += ["| 名稱 | 種類 | 說明 |", "|---|---|---|"]
            for kind, name, doc in decls:
                total[kind] += 1
                d = clean(doc) if doc else ""
                nm = f"**`{name}`**" if doc and "**" in doc else f"`{name}`"
                body.append(f"| {nm} | {KIND[kind]} | {d} |")
            body.append("")
    out += ["## 模組索引", "", "| # | 模組 | 宣告數 |", "|---|---|---|"] + toc + [""]
    stats = "、".join(f"{KIND[k].strip('*')} {v}" for k, v in total.items() if v)
    out += [f"統計：{stats}。", ""]
    out += body
    return "\n".join(out).rstrip() + "\n"


def main():
    text = render()
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text() != text:
            print("doc/theorems.md 與原始碼不同步：請執行 python3 scripts/gen_theorems.py")
            sys.exit(1)
        print("✔ doc/theorems.md 已同步")
        return
    OUT.write_text(text)
    print(f"已寫入 {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
