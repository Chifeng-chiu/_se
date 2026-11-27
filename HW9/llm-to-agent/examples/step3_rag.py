"""step3_rag.py —— RAG：幫模型外掛一個可檢索的知識庫。

核心概念
--------
RAG（Retrieval-Augmented Generation）的標準流程是：

    Chunking（切塊） → Embedding（向量化） → Retrieval（檢索） → Generation（生成）

本檔為了「零額外相依套件」與「看得見每一步」，刻意做了一個簡化版：

  1. Chunking：用 Markdown 的 `## ` 標題切段，每段就是一個 chunk。
  2. 「Embedding」：不呼叫 embedding 模型，改用中文 bigram + 英文關鍵字的集合。
  3. Retrieval：計算問題與每個 chunk 的關鍵字覆蓋率，取 top-k。
  4. Generation：把 top-k 段落編號後拼進 Prompt，要求模型只能根據資料回答。

這樣做的好處是：不用向量資料庫、不用 embedding API、結果可預測、可離線除錯。
缺點是它只懂「字面重疊」，不懂同義詞；正式環境請換成 embedding + 向量資料庫，
文件第 4 章有對照表與升級路徑。

與前一步的差異
--------------
step2 的知識只存在「對話歷史」裡；step3 把外部文件變成可檢索的段落，
每次回答前才把相關段落放進 Prompt。歷史與知識是兩條不同的資料流。

執行
----
    python examples/step3_rag.py
    python examples/step3_rag.py --dry-run                 # 只跑檢索，不呼叫模型
    python examples/step3_rag.py --query "MCP 是什麼？"
    python examples/step3_rag.py --show-prompt             # 印出完整 RAG Prompt
"""

from __future__ import annotations

import argparse
import re
from dataclasses import dataclass
from pathlib import Path

from common import (
    DATA_DIR,
    assistant_says,
    chat_completion,
    get_settings,
    info,
    make_client,
    print_settings,
    print_usage,
    run_cli,
    section,
    title,
    warn,
)

KNOWLEDGE_PATH = DATA_DIR / "knowledge.txt"

DEFAULT_QUERIES = [
    "Agent 的 max_steps 應該設多少？",
    "Ollama 本地模型要怎麼設定？",
    "高雄明天會下雨嗎？",
]

_CJK_RE = re.compile(r"[\u4e00-\u9fff]")
_WORD_RE = re.compile(r"[a-zA-Z0-9_]+")


@dataclass
class Chunk:
    index: int
    heading: str
    text: str


@dataclass
class Hit:
    score: float
    chunk: Chunk
    matched: list[str]


# ---------------------------------------------------------------------------
# 1. Chunking
# ---------------------------------------------------------------------------


def load_chunks(path: Path = KNOWLEDGE_PATH) -> list[Chunk]:
    """讀取 Markdown，並用 `## ` 標題切成 chunk。

    如果檔案沒有 `## ` 標題，就退回「用空行分段、合併到 600 字以內」的策略。
    """
    if not path.exists():
        raise FileNotFoundError(f"找不到知識檔：{path}")

    raw = path.read_text(encoding="utf-8")
    parts = re.split(r"(?m)^##\s+", raw)

    chunks: list[Chunk] = []

    # 第一個 `##` 之前的內容（標題與前言）也保留成一個 chunk。
    preamble = parts[0].strip()
    if preamble:
        lines = preamble.splitlines()
        if lines and lines[0].startswith("# "):
            lines = lines[1:]
        preamble_body = "\n".join(lines).strip()
        if len(preamble_body) >= 60:
            chunks.append(Chunk(index=1, heading="文件簡介", text=preamble_body))

    for part in parts[1:]:
        lines = part.splitlines()
        if not lines:
            continue
        heading = lines[0].strip()
        body = "\n".join(lines[1:]).strip()
        text = f"## {heading}\n{body}".strip()
        if body:
            chunks.append(Chunk(index=len(chunks) + 1, heading=heading, text=text))

    if chunks:
        return chunks

    # 退路：沒有 Markdown 標題時，用空行分段再合併。
    paragraphs = [p.strip() for p in re.split(r"\n\s*\n", raw) if p.strip()]
    buffer = ""
    for paragraph in paragraphs:
        if len(buffer) + len(paragraph) > 600 and buffer:
            chunks.append(
                Chunk(index=len(chunks) + 1, heading=f"段落 {len(chunks) + 1}", text=buffer.strip())
            )
            buffer = ""
        buffer += paragraph + "\n\n"
    if buffer.strip():
        chunks.append(
            Chunk(index=len(chunks) + 1, heading=f"段落 {len(chunks) + 1}", text=buffer.strip())
        )
    return chunks


# ---------------------------------------------------------------------------
# 2. 輕量「向量化」：中文 bigram + 英文單字
# ---------------------------------------------------------------------------


def tokenize(text: str) -> set[str]:
    """把文字轉成一個「詞彙集合」，當成超輕量的替代特徵。

    - 英文與數字：用正規表達式抓出單字，例如 max_steps、ollama、rag。
    - 中文：取相鄰兩字（bigram），例如「防呆」→ {防呆}，
      「記憶系統」→ {記憶, 憶系, 系統}。這比單字更不容易誤匹配。
    """
    lowered = text.lower()
    tokens: set[str] = set(_WORD_RE.findall(lowered))

    cjk_only = "".join(_CJK_RE.findall(lowered))
    tokens.update(cjk_only[i : i + 2] for i in range(len(cjk_only) - 1))
    return tokens


def score_chunk(query_tokens: set[str], chunk: Chunk) -> tuple[float, list[str]]:
    """計算問題與 chunk 的相關分數。

    分數 = 問題詞彙被 chunk 覆蓋的比例 + 標題命中加成。
    除以問題詞彙數，是為了避免長段落因為「字多」而佔便宜。
    """
    chunk_tokens = tokenize(chunk.text)
    overlap = query_tokens & chunk_tokens
    if not overlap:
        return 0.0, []

    coverage = len(overlap) / max(1, len(query_tokens))

    heading_tokens = tokenize(chunk.heading)
    heading_overlap = query_tokens & heading_tokens
    heading_bonus = 0.35 * len(heading_overlap) / max(1, len(query_tokens))

    matched = sorted(overlap, key=lambda token: (-len(token), token))
    return round(coverage + heading_bonus, 4), matched


def retrieve(query: str, chunks: list[Chunk], top_k: int = 3) -> list[Hit]:
    """回傳 top-k 個最相關段落；分數為 0 的段落直接丟棄。"""
    query_tokens = tokenize(query)
    scored: list[Hit] = []
    for chunk in chunks:
        score, matched = score_chunk(query_tokens, chunk)
        if score > 0:
            scored.append(Hit(score=score, chunk=chunk, matched=matched))
    scored.sort(key=lambda hit: (-hit.score, hit.chunk.index))
    return scored[: max(1, top_k)]


def format_hits(hits: list[Hit], include_score: bool = True, max_chars: int = 1400) -> str:
    """把檢索結果排成模型看得懂的參考資料區塊。

    step5 的 search_knowledge 工具會直接重用這個函式。
    """
    if not hits:
        return "知識庫沒有找到相關段落。"

    blocks: list[str] = []
    for rank, hit in enumerate(hits, start=1):
        header = f"[{rank}]"
        if include_score:
            header += f" 分數 {hit.score:.2f}"
        header += f"｜標題：{hit.chunk.heading}"
        body = hit.chunk.text[:max_chars]
        blocks.append(f"{header}\n{body}")
    return "\n\n".join(blocks)


# ---------------------------------------------------------------------------
# 3. 把檢索結果拼進 Prompt
# ---------------------------------------------------------------------------


def build_rag_prompt(query: str, hits: list[Hit]) -> str:
    references = format_hits(hits, include_score=False)
    return (
        "你是一個嚴謹的繁體中文知識助理。\n"
        "請只根據下方【參考資料】回答問題，不要使用參考資料以外的知識。\n"
        "如果參考資料不足以回答，請明確說「知識庫沒有提到這個問題」，不要猜測。\n"
        "回答時請用 [1]、[2] 標註你引用的段落。\n\n"
        "【參考資料】\n"
        f"{references}\n\n"
        "【問題】\n"
        f"{query}\n\n"
        "【作答規則】\n"
        "1. 先給出直接答案，再補充必要的細節。\n"
        "2. 每個關鍵數字或名詞後面加上對應的引用編號。\n"
        "3. 若資料互相矛盾，請指出矛盾之處。\n"
    )


def print_hits(query: str, hits: list[Hit]) -> None:
    section(f"檢索：{query}")
    if not hits:
        warn("沒有任何段落命中關鍵字。這代表問題可能超出知識庫範圍。")
        return

    print("  排名  分數    段落標題")
    print("  ----  ------  ------------------------------------------")
    for rank, hit in enumerate(hits, start=1):
        print(f"  {rank:<4}  {hit.score:<6.2f}  {hit.chunk.heading}")
    print()
    for rank, hit in enumerate(hits, start=1):
        matched = "、".join(hit.matched[:12])
        body_lines = [line for line in hit.chunk.text.splitlines() if line.strip()]
        body_preview = body_lines[1] if len(body_lines) > 1 else ""
        print(f"  [{rank}] 命中詞彙：{matched}")
        print(f"      {body_preview[:70]}…")


# ---------------------------------------------------------------------------
# 主程式
# ---------------------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser(description="Step 3：零依賴的輕量 RAG")
    parser.add_argument("--query", action="append", help="要查詢的問題，可重複指定")
    parser.add_argument("--top-k", type=int, default=3, help="取前幾個段落（預設 3）")
    parser.add_argument("--dry-run", action="store_true", help="只做切塊與檢索，不呼叫模型")
    parser.add_argument("--show-prompt", action="store_true", help="印出完整的 RAG Prompt")
    args = parser.parse_args()

    title("Step 3：RAG —— 切塊、檢索、把段落拼進 Prompt")

    if not KNOWLEDGE_PATH.exists():
        raise FileNotFoundError(
            f"找不到 {KNOWLEDGE_PATH}。請確認 data/knowledge.txt 存在。"
        )

    chunks = load_chunks(KNOWLEDGE_PATH)
    info(f"知識檔：{KNOWLEDGE_PATH}")
    info(f"切塊結果：{len(chunks)} 個 chunk")
    for chunk in chunks:
        first_line = chunk.text.splitlines()[0]
        info(f"  - chunk {chunk.index:02d}｜{len(chunk.text):>4} 字｜{first_line[:40]}")

    queries = args.query or DEFAULT_QUERIES

    settings = None
    client = None
    if not args.dry_run:
        settings = get_settings()
        client = make_client(settings)
        print()
        print_settings(settings)

    for query in queries:
        hits = retrieve(query, chunks, top_k=args.top_k)
        print_hits(query, hits)

        if args.dry_run:
            info("（--dry-run：略過模型呼叫）")
            continue

        prompt = build_rag_prompt(query, hits)
        if args.show_prompt:
            section("送出的 RAG Prompt")
            print(prompt)

        response = chat_completion(
            client,
            settings,
            [{"role": "user", "content": prompt}],
            temperature=0,
        )
        assistant_says(response.choices[0].message.content or "")
        print_usage(response)

    section("完成")
    info("觀察重點：")
    info("  1. 有命中的問題，回答會引用 [1]、[2]。")
    info("  2. 沒命中的問題（例如天氣），模型應該說知識庫沒有資料。")
    info("  3. 換成 embedding 後，語意相近但字面不同的問題也能檢索到。")
    if args.dry_run:
        info("想真的呼叫模型，請移除 --dry-run 並確認 .env 已設定。")


if __name__ == "__main__":
    run_cli(main)
