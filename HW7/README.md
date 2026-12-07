# HW7 — 金門 3D 暗空與光影足跡地圖

> 115 學年上學期｜現代軟體工程 HW7｜國立金門大學資工系｜學號 43

以**單一 `index.html`** 實作的 3D 互動地圖，把金門的暗空景點、拍攝座標與照片 EXIF 疊在同一張可旋轉、可縮放的地形上。不需要後端、不需要建置流程，用瀏覽器打開就能操作。

## 專案簡介

金門的觀星與攝影資訊多半散落在部落格、社群貼文與地圖評論裡，很難一眼看出「哪裡適合拍日出、哪裡光害最低、某張照片是在哪個座標拍的」。這個專案把這些資訊收斂成一個 3D 觀測介面：以真實經緯度投影出金門五個鄉鎮的地形，將預設景點標成光點，點擊後顯示照片、拍攝參數、觀星條件與現場故事。

除了內建的 5 個景點，使用者也可以直接點擊地形新增自己的「光影足跡」：上傳照片後自動讀取 EXIF（相機、鏡頭、光圈、快門、ISO、GPS、拍攝時間），沒有 EXIF 時套用夜拍預設值。所有自訂資料只存在瀏覽器的 LocalStorage，不會上傳到任何伺服器。

## 線上展示（Live Demo）

**<https://frosty-king-4c81.s111410543.workers.dev/>**

本專案以 **Cloudflare Workers Static Assets** 部署，直接由 Cloudflare 全球邊緣網路提供 `index.html`，自動啟用 HTTPS，無需自架伺服器。

## 畫面預覽（Screenshots）

以下畫面由 Playwright 以 1600×900 擷取，載入 Three.js 產生的 WebGL 3D 場景。

### 金門五鄉鎮 3D 暗空地形全景

![金門 3D 暗空地形全景](screenshots/01_kinmen_3d_overview.png)

金城、金寧、金湖、金沙、烈嶼五個鄉鎮的 3D 地形、光點、星空與左側 LIGHT TRACE INDEX 景點清單。

### 景點資訊面板（太武山）

![太武山景點資訊面板](screenshots/02_landmark_detail.png)

點擊景點後自動飛行到該座標，右側展開照片、EXIF、GPS、現場故事與 0–100 觀星條件評分。

### 新增光影足跡

![新增光影足跡表單](screenshots/03_add_footprint.png)

在地形上點擊放置光點後開啟新增表單，可拖曳照片讀取 EXIF；沒有 EXIF 時自動套用夜拍預設參數。

## 功能總覽

### 3D 地形與導覽

* 以 Three.js 建立金門島嶼地形，包含金城、金寧、金湖、金沙、烈嶼五個鄉鎮區塊與太武山等山峰起伏
* 鄉鎮名稱、座標 HUD、羅盤、即時時鐘與仿真掃描線／星雲／流星視覺效果
* 滑鼠左鍵旋轉、右鍵平移、滾輪縮放；一鍵重置為鳥瞰視角
* 游標所在位置即時換算 WGS84 經緯度
* 左側「LIGHT TRACE INDEX」可快速點選景點，自動飛行到該座標

### 內建光影足跡

| 代號 | 景點 | 鄉鎮 | 主題 | Bortle |
| --- | --- | --- | --- | --- |
| KM-01 | 昔果山海灘 | 金寧鄉 | 日出／飛機 | 3 |
| KM-02 | 太武山 | 金湖鎮 | 制高點／星空 | 2 |
| KM-03 | 慈湖 | 金寧鄉 | 夕陽／星空 | 3 |
| KM-04 | 建功嶼 | 金城鎮 | 潮汐／藍調 | 3 |
| KM-05 | 模範街 | 金城鎮 | 街拍／燈火 | 6 |

每個景點都有專屬照片、拍攝日期時間、EXIF 參數、GPS、現場故事與觀星條件評分。內建照片由 Canvas **程序化產生**（依主題與座標產生對應色溫與構圖），不依賴外部圖片。

### 自訂光影足跡

* 點「新增光影足跡」後直接在地形上點擊放置光點
* 輸入名稱、拖拉或選擇照片，自動讀取 EXIF
* 讀不到 EXIF 時自動套用夜拍預設參數（相機、鏡頭、光圈、快門、ISO）
* 照片壓縮為 JPEG 後與座標一起存入 LocalStorage
* 自訂足跡可從資訊面板刪除；重新整理後仍會保留

### 觀星條件面板

* 依景點緯度、Bortle 等級、雲量與月相計算 0–100 的觀測分數
* 顯示 Bortle 1–9 等級尺標、雲量百分比、月相照明百分比與觀測評語
* 面板包含照片、GPS、拍攝參數、主題標籤與現場故事

## 技術架構

| 類別 | 技術 | 說明 |
| --- | --- | --- |
| 3D 渲染 | Three.js r160（CDN import map） | 地形、光點、星空、 raycasting 點擊 |
| 相機控制 | `OrbitControls` | 旋轉、平移、縮放、飛行至景點 |
| 樣式 | Tailwind CSS（CDN）＋原生 CSS | 玻璃擬態面板、HUD、響應式排版 |
| 動畫 | GSAP 3.12 | 進場與面板動畫 |
| EXIF | exif-js 2.3 | 讀取相機、鏡頭、曝光、GPS、日期 |
| 儲存 | LocalStorage | `kinmen_light_traces_v1`，只存於本機瀏覽器 |
| 字型 | Google Fonts | Space Grotesk／Noto Sans TC／JetBrains Mono |

> 全部透過 CDN 載入，沒有 `package.json`、沒有 bundler、沒有後端。

## 快速開始

### 方式一：直接開啟

在檔案總管雙擊 `HW7/index.html`，或用瀏覽器開啟即可。

### 方式二：本機靜態伺服器（建議）

部分瀏覽器對 `file://` 的 CDN 與 Canvas 行為較嚴格，建議用簡單靜態伺服器：

```bash
cd HW7
python -m http.server 8080
```

開啟 <http://localhost:8080>。

### 環境需求

* 支援 WebGL 的現代瀏覽器（Chrome／Edge／Firefox／Safari）
* 需要網路連線載入 Three.js、Tailwind、GSAP、exif-js 與字型 CDN

## Cloudflare 邊緣部署說明與架構

### 什麼是 Cloudflare Workers / Pages？

* **Cloudflare Workers**：把程式或靜態檔案部署到 Cloudflare 全球數百個邊緣節點，使用者請求會由**最近的節點**直接回應，不必回到單一伺服器。
* **Workers Static Assets**：Workers 的靜態資產功能，適合純 HTML／CSS／JS 網站。只要指定一個資料夾，Cloudflare 就會把檔案複製到邊緣網路並自動處理快取、HTTPS 與路由。
* **Cloudflare Pages**：另一個靜態網站產品，特色是能**連結 GitHub repo**，每次 push 自動重新部署，適合需要版控與預覽網址的專案。

本專案採用 **Workers Static Assets**，設定檔為 `wrangler.toml`。

### 為什麼適合這個零後端單檔 3D 專案？

| 需求 | Cloudflare 的做法 |
| --- | --- |
| 全球存取速度 | 靜態檔案快取在全球邊緣節點，各地使用者都從最近節點下載 |
| 自動 HTTPS | 部署後即提供 `https://*.workers.dev`，憑證自動管理 |
| 零伺服器維運 | 不需要 VM、容器或反向代理，也沒有作業系統要更新 |
| 零後端成本 | 純靜態檔案，免費方案即可應付課程展示與一般流量 |
| 單檔即可部署 | `index.html` 就是完整應用，`wrangler deploy` 一個指令完成 |
| 版本與回復 | 每次部署都是一個版本，可從 Dashboard 快速回復舊版 |

### 部署架構

```text
使用者瀏覽器
    │  HTTPS
    ▼
Cloudflare 邊緣節點（最近的地理位置）
    │  快取命中 → 直接回傳 index.html
    ▼
Workers Static Assets（HW7/index.html）
    │
    └─ 瀏覽器再從 CDN 載入 Three.js、Tailwind、GSAP、exif-js、字型
```

> 本專案沒有後端 API、資料庫或伺服器端邏輯；3D 場景、EXIF 解析與 LocalStorage 全部在使用者瀏覽器內完成，因此靜態託管就是最合適的部署方式。

## Cloudflare 實戰部署步驟（Usage）

### 方法一：Wrangler CLI 部署至 Cloudflare Workers（推薦）

前置需求：Node.js 18 以上、免費 Cloudflare 帳號。

```bash
# 1. 安裝 Wrangler（Cloudflare 官方 CLI）
npm install -g wrangler

# 2. 登入 Cloudflare（會開啟瀏覽器授權）
wrangler login

# 3. 進入 HW7 資料夾
cd HW7

# 4. 本機預覽（啟動本機 Workers 模擬環境）
wrangler dev

# 5. 部署到 Cloudflare Workers
wrangler deploy
```

部署成功後，終端機會顯示類似以下的網址：

```text
https://frosty-king-4c81.s111410543.workers.dev/
```

`wrangler.toml` 已設定：

```toml
name = "frosty-king-4c81"
compatibility_date = "2026-12-07"

[assets]
directory = "."
binding = "ASSETS"
```

* `name`：Worker 名稱，需與現有 Worker 相同才能沿用同一個 `workers.dev` 網址。
* `[assets] directory = "."`：把 `HW7/` 目前資料夾的靜態檔案部署出去。
* 若使用自己的帳號，可把 `name` 改成其他名稱，部署後網址會變成 `https://<你的-worker-名稱>.<你的帳號子網域>.workers.dev/`。

### 方法二：Cloudflare Pages 連結 GitHub 自動部署

適合希望「push 後自動上線」的情境。

1. 將 `_se`（或只含 HW7 的 repo）推送到 GitHub。
2. 登入 Cloudflare Dashboard，進入 **Workers & Pages → Create → Pages → Connect to Git**。
3. 授權並選擇你的 GitHub repository。
4. 設定建置參數（本專案沒有 bundler）：
   * **Framework preset**：`None`
   * **Build command**：留空
   * **Build output directory**：`HW7`（若 Root directory 已填 `HW7`，這裡填 `.`）
5. 按 **Save and Deploy**，Cloudflare 會建立 `https://<專案名>.pages.dev` 網址。
6. 之後每次 push 到指定分支，Pages 會自動重新部署；Pull Request 也會產生預覽網址。

> 方法一適合快速更新單一 Worker；方法二適合長期維護與團隊協作。兩者都是靜態託管，不會改變本機 `python -m http.server` 的使用方式。

## 操作方式

1. **瀏覽景點**：點擊地圖上的光點，或從左側清單選擇，資訊面板會從右側展開
2. **新增足跡**：按右上「新增光影足跡」→ 在地形上點擊位置 → 輸入名稱並上傳照片 → 儲存
3. **查看拍攝資訊**：資訊面板會顯示 EXIF、GPS、觀測分數與故事
4. **刪除自訂足跡**：開啟該足跡後，按面板底部的「移除此自訂光影足跡」
5. **重置視角**：按右上角十字準星圖示回到鳥瞰視角

## 資料儲存與隱私

* 自訂足跡（名稱、座標、照片、EXIF）只寫入瀏覽器 LocalStorage
* 照片會先壓縮為 JPEG 再儲存，避免佔用過多空間
* 清除網站資料或更換瀏覽器後，自訂足跡會消失
* 專案沒有任何後端請求，也不會把照片上傳到第三方

## 專案結構

```text
HW7/
├── index.html      # 完整應用：樣式、Three.js 場景、互動邏輯、EXIF、LocalStorage
├── wrangler.toml   # Cloudflare Workers Static Assets 部署設定
├── screenshots/    # README 展示截圖（Playwright 擷取）
└── README.md
```

## 設計重點

* **經緯度投影**：以金門中心點（24.4575°N, 118.3425°E）換算公尺尺度，將 WGS84 座標投影到 Three.js 的 XZ 平面，點擊地形時再反向換算回經緯度
* **程序化照片**：內建景點沒有使用外部照片，而是依主題（日出、夕陽、星空、潮汐、街拍）與景點名稱用 Canvas 產生對應色溫與構圖，避免圖片授權問題
* **EXIF 防呆**：GPS 與拍攝時間格式不一致時會先驗證；缺欄位時退回夜拍預設值，不讓面板出現空白
* **LocalStorage 驗證**：讀取時逐筆檢查型別與照片格式，損壞資料會被忽略而不是讓整個地圖壞掉
* **效能**：裝置像素比上限 2、降低動畫移動量（`prefers-reduced-motion`）、只有需要時才更新 raycasting
* **可及性**：面板與按鈕有 `aria-label`／`aria-live`，資訊面板開啟時同步更新 `aria-hidden`

## 資料來源與聲明

* 金門鄉鎮輪廓、景點座標與地形為課程展示用的簡化資料，位置僅供示意，非精確測量值
* 內建景點照片為程式產生之示意畫面，不是真實攝影作品
* 本專案為學校課程作業，僅供個人學習與課堂展示使用
