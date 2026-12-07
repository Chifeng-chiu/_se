# HW9 — llm-to-agent

用**純 Python 標準函式庫 + `openai` SDK + `python-dotenv`** 手刻一個極簡 Agent，
不使用 LangChain、LlamaIndex、CrewAI、AutoGen 等高階框架。

## 五個階段

| 階段 | 檔案 | 多出來的能力 |
| --- | --- | --- |
| Step 1 | [`examples/step1_raw_api.py`](llm-to-agent/examples/step1_raw_api.py) | 單次 Chat Completions，觀察 request / response |
| Step 2 | [`examples/step2_memory.py`](llm-to-agent/examples/step2_memory.py) | `messages` 歷史 + 滑動視窗 |
| Step 3 | [`examples/step3_rag.py`](llm-to-agent/examples/step3_rag.py) | 切塊、檢索、拼 Prompt |
| Step 4 | [`examples/step4_tool_calling.py`](llm-to-agent/examples/step4_tool_calling.py) | JSON Schema + 外層執行工具 |
| Step 5 | [`examples/step5_mini_agent.py`](llm-to-agent/examples/step5_mini_agent.py) | Memory + RAG + 多工具 + Harness + 防呆 |

## 快速開始

```bash
cd llm-to-agent
python -m venv .venv
# Windows PowerShell
.\.venv\Scripts\Activate.ps1
python -m pip install -r requirements.txt
Copy-Item .env.example .env
# 編輯 .env，填入 OPENAI_BASE_URL / OPENAI_API_KEY / OPENAI_MODEL
python examples/step1_raw_api.py
```

支援 OpenAI、Gemini 相容端點、Ollama、vLLM、LM Studio；
換供應商只需修改 `.env`，不需改程式。

## 文件

完整說明、八章教學文件與常見問題請見
[llm-to-agent/README.md](llm-to-agent/README.md)。

> 注意：`llm-to-agent/.env` 內含 API 金鑰，已被 `.gitignore` 排除，請勿提交。
