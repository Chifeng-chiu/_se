/* ==========================================================================
   SHOWCASE DATA — 115-1 現代軟體工程年度技術報告
   All copy, metrics, screenshots, architecture nodes and snippets live here.
   ========================================================================== */

const SHOWCASE = {
  hero: {
    signals: [
      { label: 'SYSTEMS', value: '5 CONTAINERS', tone: 'blue' },
      { label: 'QUALITY', value: '47 OFFLINE TESTS', tone: 'emerald' },
      { label: 'EDGE', value: 'CLOUDFLARE ONLINE', tone: 'amber' },
      { label: 'FORMAL', value: '10 LEAN THEOREMS', tone: 'indigo' }
    ],
    bars: [26, 34, 30, 44, 39, 52, 48, 61, 57, 72, 68, 84, 78, 92]
  },

  metrics: [
    {
      value: '12',
      label: '核心工程單元',
      sub: 'HW1–HW10、DeepShield、期中與期末文件',
      icon: 'layers',
      span: 'col-span-2 row-span-2 lg:col-span-3 lg:row-span-2',
      big: true,
      accent: 'blue'
    },
    {
      value: '1,031',
      label: '專案原始檔案',
      sub: '約 25.23 MB 實作規模',
      icon: 'files',
      span: 'col-span-1 lg:col-span-3',
      accent: 'indigo'
    },
    {
      value: '6-in-1',
      label: '自動化測試沙箱',
      sub: 'HW6 TestPulse Omni 六大測試模組',
      icon: 'flask-conical',
      span: 'col-span-1 lg:col-span-3',
      accent: 'emerald'
    },
    {
      value: '47',
      label: '離線單元測試',
      sub: 'HW3 + GitHub Actions CI 自動打包',
      icon: 'check-check',
      span: 'col-span-1 lg:col-span-2',
      accent: 'sky'
    },
    {
      value: '1',
      label: 'PyPI 開源套件',
      sub: 'pyvision-bot v0.1.0 正式上架',
      icon: 'package',
      span: 'col-span-1 lg:col-span-2',
      accent: 'amber'
    },
    {
      value: '10',
      label: 'Lean 4 形式化定理',
      sub: '0 Error / 0 Warning / 無 sorry',
      icon: 'sigma',
      span: 'col-span-2 lg:col-span-2',
      accent: 'rose'
    }
  ],

  deepshield: {
    modes: [
      {
        id: 'forensics',
        tab: '模式 A｜事後深度鑑識',
        kicker: 'MODE A / POST-MORTEM FORENSICS',
        title: '上傳檔案，取得完整鑑識報告',
        description: '適合已取得的影片或音訊。使用者上傳 mp4 / mp3 / wav，後端透過非同步管線完成多模態分析，回傳偽造機率、四維度分數、異常時間軸與 Base64 圖表。',
        pipeline: [
          { icon: 'upload', label: '媒體上傳', detail: 'mp4 / mp3 / wav' },
          { icon: 'cpu', label: '深度分析', detail: 'POST /api/v1/analyze/deep' },
          { icon: 'scan-face', label: '四維評分', detail: 'voice / visual / semantic / sync' },
          { icon: 'file-chart-column', label: '鑑識輸出', detail: '機率 + 時間軸 + 圖表' }
        ],
        code: `POST /api/v1/analyze/deep
Content-Type: multipart/form-data

file: interview.mp4

→ {
  "fake_probability": 0.87,
  "trust_score": 13,
  "dimensions": {
    "voice": 0.91,
    "visual": 0.84,
    "semantic": 0.72,
    "lip_sync": 0.95
  },
  "timeline": [ ... ],
  "charts": "data:image/png;base64,..."
}`
      },
      {
        id: 'realtime',
        tab: '模式 B｜即時防護盾',
        kicker: 'MODE B / REALTIME SHIELD',
        title: '邊看邊偵測，2 秒一次的即時防護',
        description: 'Chrome MV3 擴充功能在瀏覽器中每 2 秒擷取音訊、影格與字幕，透過 WebSocket 串流到後端，即時回傳 trust_score 與警報，適合視訊會議與影音平台。',
        pipeline: [
          { icon: 'app-window', label: '瀏覽器擷取', detail: 'Chrome MV3 Extension' },
          { icon: 'radio', label: '串流上傳', detail: 'audio / frame / subtitle' },
          { icon: 'waypoints', label: 'WebSocket', detail: 'WS /api/v1/ws/realtime-scan' },
          { icon: 'bell-ring', label: '即時回饋', detail: 'trust_score + alert' }
        ],
        code: `WS /api/v1/ws/realtime-scan

↑ { "type": "audio_chunk",  "data": "..." }
↑ { "type": "video_frame",  "data": "..." }
↑ { "type": "subtitle",     "text": "..." }

→ {
  "trust_score": 42,
  "alert": "LOW_TRUST",
  "reasons": [
    "lip_sync_mismatch",
    "voice_synthetic_artifact"
  ]
}`
      }
    ],
    analyzers: [
      { name: '語音鑑識', en: 'VOICE FORENSICS', weight: 30, detail: '頻譜、韻律與合成語音痕跡；預留 Wav2Vec2。', color: 'bg-blue-600' },
      { name: '視覺深偽', en: 'VISUAL DEEPFAKE', weight: 30, detail: '臉部紋理、眨眼與邊緣不一致；預留 Xception。', color: 'bg-indigo-600' },
      { name: '防詐語意', en: 'SCAM SEMANTICS', weight: 25, detail: '話術、情緒操控與可疑指令語意分析。', color: 'bg-sky-500' },
      { name: '唇音同步', en: 'LIP-SYNC ALIGNMENT', weight: 15, detail: '唇形與語音時間對齊；預留 Whisper。', color: 'bg-cyan-500' }
    ]
  },

  hw5Nodes: [
    {
      id: 'browser',
      name: '使用者瀏覽器',
      port: 'CLIENT',
      tech: 'HTML / CSS / JavaScript',
      icon: 'monitor',
      role: '互動入口與前端體驗',
      detail: '提供留言板 UI、資源監控儀表板與操作回饋。所有請求統一送往 Nginx，前端不需要知道後端有幾個服務。',
      config: `GET  http://localhost:8080/
GET  /api/python/system
POST /api/messages`
    },
    {
      id: 'nginx',
      name: 'Nginx 反向代理',
      port: ':8080',
      tech: 'Nginx 1.25',
      icon: 'network',
      role: '統一入口與路由分流',
      detail: '作為整組微服務的唯一入口，依路徑將請求分流：/api/python/* 前往 FastAPI，其餘 /api/* 前往 Node.js，同時提供靜態前端。',
      config: `location /api/python/ {
  proxy_pass http://python:8000/;
}
location /api/ {
  proxy_pass http://node:3000/;
}`
    },
    {
      id: 'fastapi',
      name: 'FastAPI 資源監控',
      port: ':8000',
      tech: 'Python 3.11 / FastAPI / psutil',
      icon: 'activity',
      role: '系統資源監控 API',
      detail: '讀取 CPU、記憶體、磁碟與執行程序資訊，回傳 JSON 給前端儀表板。與 Node.js 服務完全獨立，可單獨重啟或水平擴充。',
      config: `GET /api/python/system
→ {
  "cpu": 23.4,
  "memory": 61.8,
  "disk": 42.1
}`
    },
    {
      id: 'node',
      name: 'Node.js 留言 CRUD',
      port: ':3000',
      tech: 'Node.js 20 / Express',
      icon: 'message-square',
      role: '留言新增、讀取與刪除',
      detail: '實作 RESTful 留言 API，包含輸入驗證、錯誤處理與資料庫連線池。透過 Docker network 連線 PostgreSQL。',
      config: `GET    /api/messages
POST   /api/messages
DELETE /api/messages/:id`
    },
    {
      id: 'adminer',
      name: 'Adminer',
      port: ':8081',
      tech: 'Adminer 4',
      icon: 'database',
      role: '資料庫網頁管理介面',
      detail: '提供輕量的資料庫瀏覽與 SQL 查詢介面，方便展示資料表結構與 CRUD 結果，不需安裝額外桌面工具。',
      config: `http://localhost:8081
System: PostgreSQL
Server: postgres
Database: app`
    },
    {
      id: 'postgres',
      name: 'PostgreSQL 15',
      port: ':5432',
      tech: 'PostgreSQL 15 + Volume',
      icon: 'hard-drive',
      role: '持久化資料層',
      detail: '儲存留言資料，使用 Docker named volume 保存資料，容器重建後資料仍不遺失。',
      config: `services:
  postgres:
    image: postgres:15
    volumes:
      - pgdata:/var/lib/postgresql/data`
    }
  ],

  timeline: [
    {
      id: 'hw1',
      badge: 'HW1',
      kicker: 'NETWORK FOUNDATION',
      title: 'my_curl.py',
      subtitle: '零第三方套件的 HTTP 客戶端',
      description: '只用 urllib 與 argparse 重現 curl 的核心行為：GET、標頭、狀態碼、無效網址防呆，並加上 MLB API 的客製解析。',
      points: ['純標準函式庫', 'HTTP 請求與錯誤處理', 'MLB API 客製解析'],
      stack: ['Python', 'urllib', 'argparse'],
      command: 'python my_curl.py https://api.github.com'
    },
    {
      id: 'hw2',
      badge: 'HW2',
      kicker: 'FULL-STACK FOUNDATION',
      title: '大學校務資訊系統',
      subtitle: 'Flask + SQLite 的角色分流系統',
      description: '以 Flask 與 SQLite 建立校務系統，搭配原生 HTML/JS 與 React 18 雙前端，實作角色權限、課表、退選與審核流程。',
      points: ['角色分流與權限', '軟刪除退選', '重複選課／審核防呆'],
      stack: ['Flask', 'SQLite', 'React 18', 'JavaScript'],
      command: 'python app.py  # http://localhost:5000'
    },
    {
      id: 'hw4',
      badge: 'HW4',
      kicker: 'COLLABORATION',
      title: 'Git 協作與 PR 流程',
      subtitle: 'Branch、Pull Request 與 Fork 實戰',
      description: '從 feature branch、Pull Request #1 合併，到使用 gh CLI 開啟組織權限並完成 Fork 流程，把團隊協作變成可重複的工程習慣。',
      points: ['Feature branch 策略', 'PR #1 合併實戰', 'gh CLI 與 Fork 文件化'],
      stack: ['Git', 'GitHub', 'gh CLI'],
      command: 'git switch -c feature/hw4'
    }
  ],

  hw3: {
    title: 'NBA Tracker',
    screenshots: [
      {
        file: '01_scoreboard.png',
        title: '比分明細主畫面',
        caption: '關注隊伍以 ★ 與橙色外框標示，比分依勝負上色；可切換日期並開啟單場數據。'
      },
      {
        file: '02_boxscore.png',
        title: '單場數據 Box Score',
        caption: '客／主兩隊逐人成績、球隊合計與逐球比賽事件，欄位可點擊排序。'
      },
      {
        file: '03_standings.png',
        title: '球隊戰績與隊徽',
        caption: '全聯盟 30 隊排名、勝率、得失差與場均得分，左側載入官方隊徽。'
      },
      {
        file: '04_trends.png',
        title: '賽季走勢與季後賽機率',
        caption: 'Canvas 自繪累積勝率折線與單場淨勝分，並顯示蒙地卡羅模擬結果。'
      },
      {
        file: '05_mini_widget.png',
        title: '置頂迷你比分小工具',
        caption: '只顯示關注隊伍的即時比分，可拖曳到桌面角落，雙擊回到主視窗。'
      }
    ],
    highlights: [
      { icon: 'layout-panel-top', title: '7 大分頁', text: '比分、Box Score、賽程、戰績、球隊、走勢與設定。' },
      { icon: 'dices', title: '蒙地卡羅模擬', text: '以 2,000 次模擬估算季後賽與附加賽機率。' },
      { icon: 'test-tube-2', title: '47 個離線測試', text: 'unittest + mock，不需連網即可驗證核心邏輯。' },
      { icon: 'workflow', title: 'CI + PyInstaller', text: 'GitHub Actions 自動測試並打包 Windows exe。' },
      { icon: 'database-backup', title: 'demo_data 快照', text: '離線展示模式，課堂發表不怕斷網或 API 異常。' }
    ]
  },

  hw6: [
    { no: '01', icon: 'container', title: 'pytest + Docker 沙箱', text: '無網路、256MB 記憶體、0.5 CPU、5 秒強停，隔離不可信程式。', tag: 'ISOLATION' },
    { no: '02', icon: 'route', title: 'httpx API 整合鏈', text: '跨服務請求鏈與 12 種斷言，驗證狀態碼、Schema 與欄位。', tag: 'API' },
    { no: '03', icon: 'mouse-pointer-click', title: 'Playwright E2E', text: '瀏覽器端到端流程、截圖存證與 Console 錯誤擷取。', tag: 'E2E' },
    { no: '04', icon: 'gauge', title: '非同步壓測', text: '量測 RPS、p50 / p95 / p99 延遲與錯誤率。', tag: 'LOAD' },
    { no: '05', icon: 'shield-alert', title: '資安無害探測', text: 'Headers、CORS、XSS 與 SQLi 的安全檢查。', tag: 'SECURITY' },
    { no: '06', icon: 'scan-eye', title: '視覺回歸 Diff', text: '像素比對與紅框標示，捕捉非預期的 UI 變化。', tag: 'VISUAL' }
  ],

  hw10: {
    title: 'Lean 4 形式化數學證明',
    subtitle: 'Curry-Howard：程式即證明',
    description: '以 Lean 4 完成 10 個定理：命題邏輯 6 題、自然數歸納 4 題。型別檢查器同時扮演編譯器與證明檢查器，讓「證明正確」成為可自動驗證的事實。',
    code: `theorem and_comm (p q : Prop) : p ∧ q ↔ q ∧ p := by
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

theorem sum_first_n (n : Nat) :
    2 * (List.range (n + 1)).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp [List.range_succ, ih]
      ring`,
    stats: ['0 Error', '0 Warning', 'No sorry']
  },

  hw7: {
    screenshots: [
      {
        file: '01_kinmen_3d_overview.png',
        title: '金門五鄉鎮 3D 地形全景',
        caption: 'Three.js 繪製的五鄉鎮地形、星空、光點與 LIGHT TRACE INDEX 景點清單。'
      },
      {
        file: '02_landmark_detail.png',
        title: '太武山景點資訊面板',
        caption: '點擊景點後飛行至座標，展開照片、EXIF、GPS、故事與觀星評分。'
      },
      {
        file: '03_add_footprint.png',
        title: '新增光影足跡表單',
        caption: '在地形上放置光點後開啟表單，可上傳照片並自動讀取 EXIF。'
      }
    ],
    cloudflare: [
      { icon: 'globe-2', title: '全球邊緣 CDN', text: '靜態檔案快取在全球節點，各地都從最近位置載入。' },
      { icon: 'lock', title: '自動 HTTPS', text: '部署即取得憑證，不需自行設定 TLS。' },
      { icon: 'server-off', title: '零伺服器維運', text: '沒有 VM、容器或作業系統需要維護。' }
    ],
    liveUrl: 'https://frosty-king-4c81.s111410543.workers.dev/',
    localFrame: '../HW7/index.html'
  },

  hw9: {
    steps: [
      {
        n: 1,
        title: 'Raw API',
        en: 'DIRECT MODEL CALL',
        summary: '先不用任何框架，直接呼叫模型 API，理解 messages、role、temperature 與 token 的真正含義。',
        bullets: ['HTTP 請求與回應格式', 'system / user / assistant 角色', '錯誤處理與 token 計算'],
        command: 'python examples/step1_raw_api.py'
      },
      {
        n: 2,
        title: 'Sliding Window Memory',
        en: 'CONTEXT MANAGEMENT',
        summary: '對話越長，context 越貴。實作滑動視窗，保留最近訊息與系統提示，讓多輪對話可控。',
        bullets: ['訊息佇列與截斷策略', '保留 system prompt', '上下文長度與成本取捨'],
        command: 'python examples/step2_memory.py'
      },
      {
        n: 3,
        title: 'RAG 切塊檢索',
        en: 'RETRIEVAL AUGMENTED GENERATION',
        summary: '把文件切塊、建立向量索引，回答前先檢索相關片段，讓模型根據資料回答而不是憑空生成。',
        bullets: ['文件切塊與 overlap', '相似度檢索', '把檢索結果注入 prompt'],
        command: 'python examples/step3_rag.py'
      },
      {
        n: 4,
        title: 'Tool Calling',
        en: 'JSON SCHEMA TOOLS',
        summary: '用 JSON Schema 描述工具，讓模型輸出可解析的呼叫意圖，再由程式執行工具並把結果送回模型。',
        bullets: ['tool schema 設計', '解析 tool_calls', '工具結果回填與第二輪推理'],
        command: 'python examples/step4_tools.py'
      },
      {
        n: 5,
        title: 'Mini Agent Loop',
        en: 'HARNESS & LOOP',
        summary: '把前面所有零件組成 Agent Loop：思考、呼叫工具、觀察結果、再思考，直到完成任務。刻意不使用現成框架。',
        bullets: ['while 迴圈與停止條件', 'tool registry 與錯誤恢復', '8 章教材與 harness 設計'],
        command: 'python examples/step5_agent.py'
      }
    ]
  },

  hw8: {
    command: 'pip install pyvision-bot',
    features: [
      { icon: 'scan-search', title: 'OpenCV 模板比對', text: '多尺度匹配與信心值門檻。' },
      { icon: 'monitor-smartphone', title: 'Desktop / ADB 雙模式', text: '同一套 API 操作桌面與 Android。' },
      { icon: 'focus', title: 'ROI / NMS', text: '限制搜尋區域並去除重疊結果。' },
      { icon: 'move-3d', title: '擬人化 jitter', text: '加入自然位移，降低機械式操作感。' }
    ]
  },

  stack: [
    {
      title: '程式語言',
      icon: 'code-2',
      items: ['Python', 'TypeScript', 'JavaScript', 'SQL', 'Lean 4', 'HTML / CSS']
    },
    {
      title: '後端與資料',
      icon: 'server',
      items: ['FastAPI', 'Flask', 'Node.js / Express', 'PostgreSQL', 'SQLite', 'WebSocket']
    },
    {
      title: '前端與視覺',
      icon: 'palette',
      items: ['React 18', 'Vite', 'Tailwind CSS', 'Three.js', 'OpenCV', 'Playwright']
    },
    {
      title: 'DevOps／雲端與測試',
      icon: 'cloud-cog',
      items: ['Docker Compose', 'Nginx', 'GitHub Actions', 'PyInstaller', 'Cloudflare Workers', 'pytest']
    },
    {
      title: 'AI 與形式化',
      icon: 'brain-circuit',
      items: ['OpenAI API', 'Gemini', 'Ollama', 'RAG', 'Tool Calling', 'Lean 4']
    }
  ],

  mindset: [
    {
      no: '01',
      icon: 'shield-half',
      title: '防呆與邊界思維',
      text: '先把錯誤情境想清楚，再寫正常流程。系統的可靠度，取決於它如何處理不正常的輸入。',
      points: ['校務系統軟刪除與重複選課防呆', 'NBA 未開賽、重複通知與 API 異常防呆', 'demo_data 離線快照容錯']
    },
    {
      no: '02',
      icon: 'git-merge',
      title: '隔離、自動化與邊緣部署',
      text: '把環境隔離、把流程自動化、把靜態資產交給邊緣網路，讓工程品質不依賴人的記憶。',
      points: ['Docker 微服務與限流測試沙箱', 'GitHub Actions CI/CD 與 PyInstaller', 'Cloudflare Workers 零維運上線']
    },
    {
      no: '03',
      icon: 'microscope',
      title: '深入底層不盲用黑盒',
      text: '框架很方便，但理解底層才能除錯與創新。能自己刻一遍，才知道什麼時候該用框架。',
      points: ['零依賴手刻 curl', '拆掉框架實作 Agent Loop', '用 Lean 4 嚴謹驗證邏輯']
    }
  ],

  footerLinks: [
    {
      kicker: 'SOURCE CODE',
      title: 'GitHub Repository',
      text: '完整作業、原始碼、文件與 CI 設定。',
      href: 'https://github.com/Chifeng-chiu/_se',
      label: 'Chifeng-chiu/_se',
      icon: 'github'
    },
    {
      kicker: 'OPEN SOURCE',
      title: 'PyPI Package',
      text: 'pyvision-bot v0.1.0，可直接 pip install。',
      href: 'https://pypi.org/project/pyvision-bot/',
      label: 'pypi.org/project/pyvision-bot',
      icon: 'package'
    },
    {
      kicker: 'LIVE DEMO',
      title: 'Cloudflare Workers',
      text: '金門 3D 暗空地圖的全球邊緣正式版。',
      href: 'https://frosty-king-4c81.s111410543.workers.dev/',
      label: 'frosty-king-4c81.workers.dev',
      icon: 'globe-2'
    }
  ],

  projects: {
    deepshield: {
      kicker: 'FLAGSHIP / SECURITY',
      title: 'DeepShield',
      subtitle: 'AI 語音與深偽影片雙層防禦系統，涵蓋事後鑑識與即時防護兩種模式。',
      stack: ['FastAPI', 'React / Vite / TS', 'Chrome MV3', 'WebSocket', 'OpenCV', 'PostgreSQL'],
      highlights: [
        '543 個檔案，完整前後端與瀏覽器擴充功能。',
        '四維度分析：語音 30%、視覺 30%、語意 25%、唇音同步 15%。',
        '保留 load_deep_model() 介面，可掛載 Xception / Wav2Vec2 / Whisper。',
        '事後鑑識輸出機率、時間軸與 Base64 圖表；即時模式每 2 秒回傳 trust_score。'
      ],
      command: 'docker compose up --build',
      link: 'https://github.com/Chifeng-chiu/_se'
    },
    hw1: {
      kicker: 'HW1 / NETWORK',
      title: 'my_curl.py',
      subtitle: '零第三方套件的命令列 HTTP 客戶端。',
      stack: ['Python', 'urllib', 'argparse'],
      highlights: ['重現 curl 的 GET、標頭與狀態碼輸出。', '無效網址與連線錯誤防呆。', '加上 MLB API 的客製化資料解析。'],
      command: 'python my_curl.py https://api.github.com'
    },
    hw2: {
      kicker: 'HW2 / FULL-STACK',
      title: '大學校務資訊系統',
      subtitle: 'Flask + SQLite，搭配原生前端與 React 18 雙介面。',
      stack: ['Flask', 'SQLite', 'React 18', 'JavaScript', 'HTML/CSS'],
      highlights: ['角色分流：學生、教師、行政。', '課表、選課、軟刪除退選。', '重複選課與重複審核防呆。'],
      command: 'python app.py'
    },
    hw3: {
      kicker: 'HW3 / QUALITY',
      title: 'NBA Tracker',
      subtitle: 'Tkinter 桌面應用，結合即時資料、離線測試與 CI 打包。',
      stack: ['Python', 'Tkinter', 'ESPN API', 'unittest', 'GitHub Actions', 'PyInstaller'],
      highlights: ['7 大分頁與迷你置頂小工具。', 'Canvas 自繪賽季走勢與蒙地卡羅季後賽機率。', '47 個離線 unittest 與 GitHub Actions 自動打包 exe。', 'demo_data 離線快照，課堂展示不怕斷網。'],
      command: 'python demo_offline.py'
    },
    hw4: {
      kicker: 'HW4 / COLLABORATION',
      title: 'Git 協作與 PR 流程',
      subtitle: '從 branch 到 Pull Request，再到 Fork 與組織權限。',
      stack: ['Git', 'GitHub', 'gh CLI'],
      highlights: ['Feature branch 與合併策略。', 'PR #1 實際合併。', 'gh CLI 開啟組織權限並完成 Fork 實戰。'],
      command: 'gh pr create --base main'
    },
    hw5: {
      kicker: 'HW5 / INFRASTRUCTURE',
      title: 'Docker 五容器微服務',
      subtitle: 'Nginx 反向代理、FastAPI、Node.js、PostgreSQL 與 Adminer。',
      stack: ['Docker Compose', 'Nginx', 'FastAPI', 'Node.js', 'PostgreSQL', 'Adminer'],
      highlights: ['單一入口 :8080，依路徑分流到不同服務。', 'FastAPI 資源監控與 Node.js 留言 CRUD 各自獨立。', 'PostgreSQL named volume 持久化，Adminer 方便展示。'],
      command: 'docker compose up --build'
    },
    hw6: {
      kicker: 'HW6 / TESTING',
      title: 'TestPulse Omni',
      subtitle: '六合一自動化測試沙箱：隔離、API、E2E、壓測、資安與視覺回歸。',
      stack: ['pytest', 'Docker', 'httpx', 'Playwright', 'asyncio', 'OpenCV'],
      highlights: ['Docker 沙箱：無網路、256MB、0.5 CPU、5 秒強停。', 'API 整合鏈與 12 種斷言。', '非同步壓測、資安探測與像素 Diff。'],
      command: 'docker compose run --rm testpulse'
    },
    hw7: {
      kicker: 'HW7 / 3D × EDGE',
      title: '金門 3D 暗空與光影足跡地圖',
      subtitle: 'Three.js 單檔 3D 互動地圖，部署於 Cloudflare Workers。',
      stack: ['Three.js', 'Tailwind CSS', 'GSAP', 'exif-js', 'Cloudflare Workers'],
      highlights: ['五鄉鎮 3D 地形、星空與可點擊光點。', '照片 EXIF、GPS、故事與觀星評分面板。', '自訂光影足跡存入 LocalStorage。', 'Cloudflare Workers 全球邊緣部署，自動 HTTPS。'],
      command: 'cd HW7 && wrangler deploy',
      link: 'https://frosty-king-4c81.s111410543.workers.dev/'
    },
    hw8: {
      kicker: 'HW8 / OPEN SOURCE',
      title: 'pyvision-bot',
      subtitle: '正式上架 PyPI 的電腦視覺自動化套件。',
      stack: ['Python', 'OpenCV', 'PyPI', 'ADB'],
      highlights: ['多尺度模板比對與信心值門檻。', 'Desktop / ADB 雙模式。', 'ROI、NMS 與擬人化 jitter。', 'v0.1.0 正式發佈於 PyPI。'],
      command: 'pip install pyvision-bot',
      link: 'https://pypi.org/project/pyvision-bot/'
    },
    hw9: {
      kicker: 'HW9 / AI AGENT',
      title: 'llm-to-agent',
      subtitle: '五階段教材，從 Raw API 到手刻 Agent Loop。',
      stack: ['Python', 'OpenAI API', 'Gemini', 'Ollama', 'RAG', 'Tool Calling'],
      highlights: ['Step 1–5：Raw API、Memory、RAG、Tools、Agent Loop。', '刻意拆掉框架，理解每一層機制。', '8 章教材與 harness 設計。', '支援 OpenAI / Gemini / Ollama，以 .env 切換。'],
      command: 'python examples/step5_agent.py'
    },
    hw10: {
      kicker: 'HW10 / FORMAL METHODS',
      title: 'Lean 4 形式化數學證明',
      subtitle: '以 Curry-Howard 對應，讓程式即證明。',
      stack: ['Lean 4', 'Theorem Proving', 'Mathlib'],
      highlights: ['命題邏輯 6 題。', '自然數歸納 4 題。', '0 Error / 0 Warning / 無 sorry。'],
      command: 'lake build'
    },
    docs: {
      kicker: 'DOCUMENTATION',
      title: '期中、期末與學習反思',
      subtitle: '把一學期的工程決策、取捨與反思整理成可閱讀的文件。',
      stack: ['Markdown', 'Mermaid', 'Technical Writing'],
      highlights: ['期末整理與課程地圖。', '各作業 README 與操作說明。', '學習反思與技術取捨紀錄。'],
      command: 'open 期末整理/README.md'
    }
  }
};

window.SHOWCASE = SHOWCASE;
