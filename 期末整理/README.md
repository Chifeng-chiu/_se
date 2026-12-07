<div align="center">

# 🚀 軟體工程（Software Engineering）期末成果總覽

### 從底層網路協定、全端系統、Docker 微服務到 AI 深偽防禦的完整實作紀錄

![Python](https://img.shields.io/badge/Python-3776AB?style=for-the-badge&logo=python&logoColor=white)
![FastAPI](https://img.shields.io/badge/FastAPI-009688?style=for-the-badge&logo=fastapi&logoColor=white)
![React](https://img.shields.io/badge/React-20232A?style=for-the-badge&logo=react&logoColor=61DAFB)
![Docker](https://img.shields.io/badge/Docker-2496ED?style=for-the-badge&logo=docker&logoColor=white)
![Three.js](https://img.shields.io/badge/Three.js-000000?style=for-the-badge&logo=three.js&logoColor=white)
![Playwright](https://img.shields.io/badge/Playwright-2EAD33?style=for-the-badge&logo=playwright&logoColor=white)
![PostgreSQL](https://img.shields.io/badge/PostgreSQL-316192?style=for-the-badge&logo=postgresql&logoColor=white)
![GitHub Actions](https://img.shields.io/badge/GitHub_Actions-2088FF?style=for-the-badge&logo=github-actions&logoColor=white)

**作者：邱祺峰（Chifeng-chiu）｜國立金門大學 資訊工程學系**  
**學號 / 座號：`43`｜儲存庫：`Chifeng-chiu/_se`**

</div>

---

> [!IMPORTANT]
> **本學期開發成果摘要**  
> 本儲存庫完整收錄軟體工程課程之 **HW1 – HW10 每週實作** 與 **期中核心專題 DeepShield**。整體開發橫跨 **CLI 工具、全端 Web、桌面應用、CI/CD 自動化、五容器微服務、六維度測試平台、3D 空間視覺化、PyPI 套件發佈、LLM Agent 原理** 以及 **多模態 AI 即時防禦系統**，展現從單機腳本一路演進至分散式系統、自動化測試與 AI 應用的完整工程能力。

---

## 🖥️ 期末成果展示網站（上台報告用）

> [!TIP]
> 以「科技大廠年度技術發佈會」風格打造的零建置靜態簡報網站，整合一學期的量化成果、DeepShield 旗艦專區、三大研發部門頁籤、真實介面截圖與 3D 現場展示。

- **🌐 GitHub Pages 線上版**：<https://chifeng-chiu.github.io/_se/showcase/>
- **網站原始碼**：[`showcase/`](https://github.com/Chifeng-chiu/_se/tree/main/showcase)（`index.html` + `data.js` + `app.js`，無需 `npm install`）
- **本機預覽**：於儲存庫根目錄執行 `python -m http.server 8000`，開啟 <http://localhost:8000/showcase/index.html>
- **內容包含**：Hero 主視覺、Bento 工程數據牆、DeepShield 雙模式互動、HW3／HW7 截圖輪播與燈箱、HW5 可點擊架構圖、HW9 五階段步驟條、HW8 一鍵複製終端機、技術棧矩陣與快速入口。

---

## 🗺️ 課程技術演進地圖

```mermaid
graph LR
    A[HW1: 底層網路請求<br/>my_curl.py] --> B[HW2: 全端系統<br/>校務資訊系統]
    B --> C[HW3: 桌面應用 + CI<br/>NBA Tracker]
    C --> D[HW4: 協作流程<br/>Git / PR / Fork]
    D --> E[HW5: 容器化微服務<br/>Docker 5-Containers]
    E --> F[HW6: 品質保證<br/>TestPulse Omni]
    F --> G[HW7: 3D 互動視覺<br/>金門光影地圖]
    G --> H[HW8: 套件發佈<br/>pyvision-bot / PyPI]
    H --> I[HW9: AI Agent<br/>llm-to-agent]
    I --> J[HW10: 形式化驗證<br/>Lean 4]
    J --> K[期中專題: AI 防禦<br/>DeepShield]
```

---

## 📂 作業與專題總覽表

| 編號 | 專案名稱 | 核心技術棧 | 關鍵亮點 | 狀態 | 快速連結 |
| :---: | :--- | :--- | :--- | :---: | :---: |
| **HW1** | **my_curl.py 網路工具** | Python `urllib`, `argparse` | 模擬 `curl`、例外防呆、MLB 賽程 API 專屬解析 | ✅ 完成 | [前往](../HW1) |
| **HW2** | **大學校務資訊系統** | Flask, SQLite, JS / React | 權限分流、加退選防呆、請假審核、雙版本前端 | ✅ 完成 | [前往](../HW2) |
| **HW3** | **NBA Tracker 桌面工具** | Tkinter, ESPN API, `unittest`, CI | 7 大分頁、47 項免連網測試、蒙地卡羅模擬、打包 | ✅ 完成 | [前往](../HW3) |
| **HW4** | **Git 協作實作紀錄** | Git, GitHub PR / Fork | Branch 開發、PR #1 合併、Private Fork 權限驗證 | ✅ 完成 | [前往](../HW4) |
| **HW5** | **Docker 五容器微服務** | Compose, Nginx, Node, FastAPI, PG | 反向代理、CRUD、即時資源監控、資料持久化 | ✅ 完成 | [前往](../HW5) |
| **HW6** | **TestPulse Omni 測試平台** | FastAPI, Playwright, Docker, Chart.js | 單元/整合/E2E/壓測/資安/視覺回歸 六合一 | ✅ 完成 | [前往](../HW6) |
| **HW7** | **金門 3D 暗空光影地圖** | Three.js, Tailwind, GSAP, EXIF | 3D 地形建模、EXIF GPS 自動定位、運鏡動畫 | ✅ 完成 | [前往](../HW7) |
| **HW8** | **pyvision-bot 影像自動化套件** | OpenCV, mss, pyautogui, ADB | 模板比對、NMS 去重、等待流程、已發佈 PyPI 0.1.0 | ✅ 完成 | [前往](../HW8) |
| **HW9** | **llm-to-agent 極簡 Agent** | Python, OpenAI SDK, RAG, Tool Calling | 不用框架，從 API 一路手刻 Memory／RAG／Agent Loop | ✅ 完成 | [前往](../HW9) |
| **HW10** | **Lean 4 形式化數學證明** | Lean 4, lean-minilib | 10 個定理、0 Error、0 Warning、無 `sorry` | ✅ 完成 | [前往](../HW10) |
| **期中** | **DeepShield AI 防禦系統** | FastAPI, React, Chrome MV3, WS | 深度鑑識儀表板 + 瀏覽器即時防護盾雙模式 | ✅ 完成 | [前往](../DeepShield) |

---

## 🛡️ 核心代表作：DeepShield（AI 語音／深偽影片雙層防禦系統）

> [!TIP]
> **設計理念**：面對日益氾濫的 AI 變聲與換臉詐騙，DeepShield 提供「事後深度鑑識」與「當下即時攔截」雙層架構，並保留深度學習模型熱插拔介面。

### 系統架構流程

```mermaid
flowchart TD
    subgraph ModeA [模式 A：Web 深度鑑識平台]
        U1[上傳 mp4 / mp3 / wav] --> API[FastAPI 後端分析引擎]
        API --> D1[React 儀表板<br/>偽造機率 / 四維度評分 / 異常時間軸]
    end

    subgraph ModeB [模式 B：Chrome Extension MV3 即時防護盾]
        U2[瀏覽器影音 / 通話畫面] -->|WebSocket 每 2 秒串流<br/>音訊 + 影格 + 字幕| API
        API -->|即時回傳 Trust Score| W1[風險警示彈窗與即時防詐提醒]
    end

    API --> A1[語音分析器 30%]
    API --> A2[視覺鑑識器 30%]
    API --> A3[防詐語意分析 25%]
    API --> A4[唇音同步檢測 15%]
```

### 核心特色
- **多模態加權評分**：綜合語音（30%）、視覺（30%）、防詐語意（25%）與唇音同步（15%）四大維度計算可信度。
- **即開即用與高擴充性**：內建啟發式（Heuristic）Baseline 可直接部署展示，同時預留標準化介面以便後續無縫掛載大型 AI 模型。

---

## 📌 各週作業深度拆解

### 🔹 HW1 — `my_curl.py` 命令列網路請求工具
- **核心功能**：完全使用 Python 內建標準函式庫（`urllib`、`argparse`）實作類 `curl` 行為，支援抓取網頁 HTML、呼叫 API 與完整錯誤防呆。
- **客製化擴充**：針對 MLB 賽程 API 實作專屬資料解析器，格式化輸出「`客場 VS 主場｜地點｜狀態`」，並附上 `index.html` 成果展示頁。

### 🔹 HW2 — 大學校務資訊系統
- **系統架構**：以 Flask + SQLite 建立 RESTful API 後端，並同時實作 **原生 HTML/JS** 與 **React** 雙版本前端作為開發對照。
- **核心業務邏輯**：
  - 帳號認證與角色權限分流（學生端／管理員端）。
  - 依學期動態查詢並繪製個人星期課表。
  - 線上加退選機制（內建重複選課檢查、課程名額控管與軟刪除）。
  - 學生線上請假（病／事／公／喪／其他）與管理員假單審核（批准／退回，防止重複審核）。

### 🔹 HW3 — NBA Tracker 桌面即時追蹤工具
- **功能規模**：以純標準函式庫搭配 Tkinter 串接 ESPN 公開 API，打造 7 大分頁（即時比分、單場數據、未來賽程、球隊戰績、球隊詳情、賽季走勢、系統設定）。
- **進階體驗**：支援開賽前 20 分鐘／開打／完賽的 **Windows Toast 通知**、迷你置頂比分小工具、隊徽本地快取、文字直播、**蒙地卡羅季後賽機率模擬** 與離線示範模式。
- **軟體工程實踐**：撰寫 **47 個免連網 `unittest` 單元測試**，整合 **GitHub Actions CI** 自動驗證，並透過 PyInstaller 打包成獨立執行檔。

### 🔹 HW4 — Git 分支／合併／Fork／PR 協作紀錄
- **實作內容**：完整演練並記錄團隊開發標準流程，包含建立 `developGitBranch`、提交 `gitBranch.md`、發起 PR #1 合併回 `main`，以及設定 Organization Private Fork 權限並完成個人帳號 Fork 驗證。

### 🔹 HW5 — Docker 五容器微服務架構
- **容器編排（`docker-compose.yml`）**：
  1. **Nginx**：靜態網頁託管與統一反向代理入口。
  2. **Node.js**：負責留言板 CRUD REST API。
  3. **Python FastAPI**：提供主機 CPU / Memory 即時效能監控 API。
  4. **PostgreSQL**：透過 Docker Volume 實現資料庫持久化。
  5. **Adminer**：輕量級 Web 資料庫管理後台。
- **前端介面**：4 張服務狀態即時監控卡、完整留言互動介面，以及每 3 秒自動輪詢更新的資源監控進度條。

### 🔹 HW6 — TestPulse Omni 六合一自動化測試平台
- **系統架構**：FastAPI + SQLAlchemy + SQLite 後端儲存歷史測試紀錄（`test_history`），搭配 Tailwind CSS + Monaco Editor + Chart.js 打造的深色科技風儀表板。
- **六大測試模組**：
  1. **單元測試**：`pytest` 搭配高隔離度 Docker 沙箱（無網路、256MB 記憶體、0.5 CPU、5 秒強制終止）。
  2. **整合測試**：`httpx` 多步驟 API 呼叫鏈、變數插值傳遞與多種斷言檢核。
  3. **E2E 端對端測試**：Playwright 自動化瀏覽器操作、Console Error 擷取與畫面截圖。
  4. **效能壓力測試**：非同步高併發壓測，統計 RPS 與 `p50 / p90 / p95 / p99` 延遲分佈時間軸。
  5. **資安掃描**：檢測 Security Headers、Cookie 屬性、CORS 設定與無害 XSS / SQLi 探測並給予風險評分。
  6. **視覺回歸測試**：自動比對 Baseline 與 Current 畫面並以紅色高亮標示像素差異。

### 🔹 HW7 — 金門 3D 暗空與光影足跡地圖
- **3D 視覺與互動**：單檔高度整合 Three.js 建構金門 3D 地形與鄉鎮分區，內建昔果山海灘、太武山、慈湖、建功嶼、模範街等 5 大地標。
- **特色功能**：支援上傳照片並自動解析 **EXIF（GPS 經緯度與拍攝參數）** 直接在 3D 地圖上建立光影足跡，結合 **GSAP 運鏡動畫**、鳥瞰視角重置與玻璃擬態（Glassmorphism）UI。

### 🔹 HW8 — pyvision-bot 影像自動化套件
- **套件發佈**：以 OpenCV 模板比對為核心，打包為 `pyvision-bot` 並發佈至 **PyPI 0.1.0**（`pip install pyvision-bot`）。
- **雙模式**：Desktop（`mss` 截圖 + `pyautogui` 操作）與 ADB（`adb exec-out screencap` + `adb shell input`）。
- **工程細節**：`find()`／`find_all()`、ROI 裁切、NMS 去重、`wait_for()`／`wait_and_click()`、jitter 擬人化延遲，並附 `py.typed` 與單元測試。

### 🔹 HW9 — llm-to-agent 極簡 Agent
- **設計理念**：刻意不用 LangChain、LlamaIndex、CrewAI、AutoGen，只用 Python 標準函式庫 + `openai` + `python-dotenv`。
- **五階段**：原始 API → Memory 滑動視窗 → RAG 檢索 → Tool Calling → 完整 Mini Agent（Harness + 防呆 + 錯誤自癒）。
- **配套教材**：8 章文件與可獨立執行的 `step1`～`step5`，支援 OpenAI、Gemini 相容端點、Ollama、vLLM、LM Studio。

### 🔹 HW10 — Lean 4 形式化數學證明
- **形式化驗證**：以 Lean 4 + `lean-minilib` 完成 10 個定理，**0 Error、0 Warning、完全不使用 `sorry`**。
- **命題邏輯 6 題**：三段論、AND／OR 交換律、逆否命題、雙條件對稱性、笛摩根定律。
- **自然數 4 題**：左加法單位元、加法結合律、加法交換律、零乘法性質，使用 `induction`、`rw`、`rfl` 等 tactic。

---

## 🎯 後續維護

- [x] 補齊 **HW8** 實作與說明文件（已發佈 PyPI 0.1.0）
- [x] 補齊 **HW9**、**HW10** 索引與文件
- [x] 為 HW7 補上 3D 畫面截圖（README 與 `HW7/screenshots/` 已完成）
- [x] 建置 **互動式作品集總覽網頁**（`showcase/`，整合所有作業展示與動態特效）
- [ ] 錄製核心系統（DeepShield / TestPulse Omni / 金門 3D 地圖）備用 Demo 影片
- [ ] 保持 `.env` 與 API 金鑰不進版控；定期確認 `.gitignore` 規則
