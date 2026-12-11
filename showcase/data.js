/* ==========================================================================
   SHOWCASE DATA — 115-1 現代軟體工程年度技術報告（精簡上台版 v2）
   ========================================================================== */

const SHOWCASE = {
  hero: {
    signals: [
      { label: 'SYSTEMS', value: '5 CONTAINERS', tone: 'blue', target: 'hw5' },
      { label: 'QUALITY', value: '47 OFFLINE TESTS', tone: 'emerald', target: 'hw3' },
      { label: 'EDGE', value: 'CLOUDFLARE ONLINE', tone: 'amber', target: 'hw7' },
      { label: 'FORMAL', value: 'ZERO SORRYAX CI', tone: 'indigo', target: 'hw10' },
      { label: 'FLAGSHIP', value: '4-DIM DEEPFAKE AI', tone: 'rose', target: 'deepshield' }
    ],
    bars: [26, 34, 30, 44, 39, 52, 48, 61, 57, 72, 68, 84, 78, 92]
  },

  stack: [
    {
      title: '程式語言',
      icon: 'code-2',
      items: ['Python 3.10+', 'TypeScript', 'JavaScript', 'SQL', 'Lean 4', 'HTML / CSS']
    },
    {
      title: '後端與資料',
      icon: 'server',
      items: ['FastAPI', 'Flask 3.0', 'Node.js / Express', 'PostgreSQL 15', 'SQLite', 'WebSocket']
    },
    {
      title: '前端與視覺',
      icon: 'palette',
      items: ['React 18', 'Vite', 'Tailwind CSS', 'Three.js r160', 'OpenCV', 'Playwright']
    },
    {
      title: 'DevOps／雲端與測試',
      icon: 'cloud-cog',
      items: ['Docker Compose', 'Nginx', 'GitHub Actions', 'PyInstaller', 'Cloudflare Workers', 'pytest']
    },
    {
      title: 'AI 與形式化',
      icon: 'brain-circuit',
      items: ['OpenAI / Gemini', 'Ollama', 'RAG Chunking', 'Tool Calling', 'Agent Harness', 'Lean 4 Core']
    }
  ],

  mindset: [
    {
      no: '01',
      icon: 'shield-half',
      title: '防呆與邊界思維',
      text: '先把錯誤情境想清楚，再寫正常流程。系統的可靠度，取決於它如何處理不正常的輸入與斷線狀態。',
      points: [
        '校務系統軟刪除、名額控管與重複審核狀態機防呆',
        'NBA 未開賽標記、平手異常過濾與 demo_data 離線快照',
        'DeepShield 缺 ffmpeg 自動降級與 HW7 損壞 LocalStorage 容錯'
      ]
    },
    {
      no: '02',
      icon: 'git-merge',
      title: '隔離、自動化與邊緣部署',
      text: '把環境隔離、把驗證流程自動化、把靜態資產交給邊緣網路，讓工程品質不依賴人的記憶。',
      points: [
        'Docker 五容器 Bridge 隔離與 TestPulse 無網路限流沙箱',
        'GitHub Actions CI/CD、47 項離線測試與 PyInstaller 自動打包',
        'Cloudflare Workers 零維運上線與 PyPI 標準化開源發佈'
      ]
    },
    {
      no: '03',
      icon: 'microscope',
      title: '深入底層不盲用黑盒',
      text: '框架很方便，但理解底層才能除錯與創新。能自己刻一遍，才知道什麼時候該用框架。',
      points: [
        '零第三方套件手刻 urllib curl 與 Tkinter 桌面事件輪詢',
        '刻意拆掉框架以純 Python 實作 Memory / RAG / Tool / Agent Loop',
        '以 Lean 4 零 Mathlib 實踐公理透明與 CI 自動稽核'
      ]
    }
  ],

  footerLinks: [
    {
      kicker: 'SOURCE CODE',
      title: 'GitHub Repository',
      text: '完整 11 個實作單元、原始碼、README 文件與 CI 設定。',
      href: 'https://github.com/Chifeng-chiu/_se',
      label: 'Chifeng-chiu/_se',
      icon: 'github'
    },
    {
      kicker: 'OPEN SOURCE',
      title: 'PyPI Package',
      text: 'pyvision-bot v0.1.0，一行 pip install 即可使用的跨平台影像自動化套件。',
      href: 'https://pypi.org/project/pyvision-bot/',
      label: 'pypi.org/project/pyvision-bot',
      icon: 'package'
    },
    {
      kicker: 'LIVE DEMO',
      title: 'Cloudflare Workers',
      text: 'HW7 金門 3D 暗空與光影足跡地圖的全球邊緣正式部署版。',
      href: 'https://frosty-king-4c81.s111410543.workers.dev/',
      label: 'frosty-king-4c81.workers.dev',
      icon: 'globe-2'
    }
  ]
};

window.SHOWCASE = SHOWCASE;

// 現代軟體工程 115-1 期末展示網站 — 完整白皮書資料檔
// 所有內容均萃取自各專案 README.md，圖片一律採用相對路徑以相容本機與 GitHub Pages。

window.SHOWCASE_DATA = {
  course: {
    code: '現代軟體工程 // 115-1',
    subtitle: '國立金門大學 資工系｜邱祺峰 #43｜指導教師：陳鍾誠',
    heroTitle: '現代軟體工程 115-1 技術白皮書',
    heroLead:
      '從單機 Python CLI 網路請求腳本出發，依序跨越全端 Web、零依賴桌面端與 CI/CD、Git 團隊協作、Docker 多容器微服務、六合一自動化測試平台、WebGL 3D 邊緣部署、PyPI 開源套件發佈、純手刻 AI Agent、Lean 4 形式化數學驗證，以及雙層 AI 深偽防禦期中專題的完整工程演進紀錄。',
    quickLinks: [
      {
        label: 'GitHub Repository',
        sub: 'Chifeng-chiu/_se',
        url: 'https://github.com/Chifeng-chiu/_se',
        icon: 'github'
      },
      {
        label: 'PyPI 公開套件',
        sub: 'pyvision-bot 0.1.0',
        url: 'https://pypi.org/project/pyvision-bot/',
        icon: 'package'
      },
      {
        label: 'Cloudflare Workers',
        sub: 'HW7 3D 線上展示',
        url: 'https://frosty-king-4c81.s111410543.workers.dev/',
        icon: 'cloud'
      }
    ]
  },

  techStackSummary: [
    {
      category: '程式語言與核心執行環境',
      items: [
        'Python 3.9–3.14（標準函式庫 urllib / argparse / tkinter / unittest）',
        'JavaScript (ES6+) & TypeScript',
        'Node.js 20 (Express)',
        'Lean 4（純 core，零 Mathlib 依賴）',
        'HTML5 / CSS3 / SQL / Shell / PowerShell'
      ]
    },
    {
      category: '前後端架構與資料儲存',
      items: [
        'Flask 3.0 + flask-cors + Jinja2 Templates',
        'FastAPI + Uvicorn + SQLAlchemy + WebSocket',
        'React 18 + Vite + Tailwind CSS + Monaco Editor + Chart.js',
        'Three.js r160 (WebGL / OrbitControls) + GSAP 3.12 + exif-js',
        'PostgreSQL 15 / SQLite / LocalStorage / JSON 原子寫入'
      ]
    },
    {
      category: 'DevOps、雲端邊緣與品質工程',
      items: [
        'Docker / Docker Compose（Bridge Network、Named Volumes、Docker SDK 沙箱）',
        'Nginx 反向代理 + Adminer 資料庫管理',
        'GitHub Actions CI/CD（unittest / PyInstaller 打包 / Lean 公理稽核）',
        'Git Branch / Merge / Fork / Pull Request + GitHub CLI (gh)',
        'Cloudflare Workers Static Assets（Wrangler CLI）& PyPI（build / twine）',
        'pytest / Playwright Chromium / httpx.AsyncClient / Pillow 視覺回歸'
      ]
    },
    {
      category: 'AI、影像自動化與形式化驗證',
      items: [
        'OpenCV (cv2.matchTemplate / NMS) + mss + PyAutoGUI + Android ADB',
        'OpenAI 相容 SDK（支援 OpenAI / Gemini / Ollama 本地推論）',
        '純手刻 Memory / RAG Chunking / Tool Calling JSON Schema / Agent Harness',
        'Chrome Extension MV3 即時串流防護 + 多模態音訊／視覺／唇音／語意鑑識',
        'Lean 4 形式化證明、grind Tactic 橋接、AxiomAudit 自動公理白名單稽核'
      ]
    }
  ],

  projects: [
    // =========================================================================
    // HW1
    // =========================================================================
    {
      id: 'hw1',
      code: 'HW1',
      cardIndex: '01',
      group: 'homework',
      shortName: 'my_curl 網路工具',
      shortTitle: 'my_curl 命令列網路工具',
      stageTag: '網路底層',
      slideBullets: [
        '零第三方套件依賴，純以 urllib 與 argparse 實作 CLI',
        '特製化解析 MLB 官方 JSON，降噪輸出即時純文字賽程',
        '內建無效網址與連線異常攔截，確保執行絕不崩潰'
      ],
      speakerCue: '「這學期從最底層開始。HW1 我完全不裝任何第三方套件，只用 Python 內建的 urllib 跟 argparse 手刻一個 curl 工具，還幫它加上網址防呆，跟專門解析 MLB 賽程 API 的功能，把原本很亂的 JSON 整理成一眼就能看懂的對戰清單。」',
      categoryTag: 'CLI',
      fullTitle: 'my_curl.py — Python 命令列網路請求與賽程解析工具',
      oneLiner: '完全採用 Python 內建函式庫實作的輕量級 curl 工具，整合例外防呆與 MLB 官方賽程 JSON 結構化播報。',
      techTags: ['Python 標準函式庫', 'urllib', 'argparse', 'JSON Parsing', 'HTTP GET', 'CLI'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW1',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW1/README.md',
      liveUrl: 'https://chifeng-chiu.github.io/_se/HW1/index.html',
      links: [
        { label: 'GitHub Pages ↗', url: 'https://chifeng-chiu.github.io/_se/HW1/index.html', kind: 'github-pages' }
      ],
      overviewParagraphs: [
        '本專案為現代軟體工程課程的第一個實作單元，聚焦於「不依賴第三方套件、直擊底層協定與命令列介面設計」。透過 Python 標準函式庫中的 urllib 與 argparse，手工打造出具備基本 curl 行為的命令列網路請求工具 my_curl.py，能在任何標準 Python 環境中直接發送 HTTP GET 請求並擷取網頁 HTML 原始碼或 RESTful API 回傳內容。',
        '除了通用的原始碼抓取與 API 除錯輸出外，工具進一步針對 MLB 官方公開賽程 API（statsapi.mlb.com）設計了特製化解析管線：當偵測到賽程 JSON 結構時，會自動過濾冗長巢狀欄位，精煉轉換為「客場 VS 主場 | 比賽地點 | 賽事狀態」的純文字即時播報清單，同時內建網址與連線例外攔截機制，確保遇到無效 URL 時能印出清楚錯誤提示而不崩潰。'
      ],
      visualType: 'terminal',
      terminalDemo: {
        filename: 'terminal — python my_curl.py (MLB Schedule API)',
        badge: 'Python Stdlib CLI',
        tabs: [
          {
            label: 'MLB API 結構化播報',
            lang: 'bash',
            code: `$ python my_curl.py "https://statsapi.mlb.com/api/v1/schedule?sportId=1&teamId=119&date=2026-09-11"

[GET] https://statsapi.mlb.com/api/v1/schedule?sportId=1&teamId=119&date=2026-09-11
HTTP 200 OK · Content-Type: application/json

=== MLB 賽程自動解析播報 ===
客場 VS 主場                          | 比賽地點               | 狀態
-----------------------------------------------------------------------
Los Angeles Dodgers VS Colorado Rockies | Coors Field            | Scheduled`
          },
          {
            label: 'HTML 抓取與錯誤防呆',
            lang: 'bash',
            code: `# 1. 標準網頁原始碼抓取（HTTP GET）
$ python my_curl.py "https://example.com"
<!doctype html>
<html>
<head><title>Example Domain</title></head>
...

# 2. 無效網址防呆攔截（捕捉 URLError / ValueError，不拋出未處理 traceback）
$ python my_curl.py "htp://invalid-url-test"
[錯誤] 無效的網址格式或無法建立網路連線，請確認 URL 是否包含正確的 http:// 或 https:// 協定。`
          }
        ],
        note: '示範輸出對應 HW1 README 所記載的四大核心能力：HTML 抓取、JSON API 串接、無效網址防呆與 MLB 賽程特製化解析。'
      },
      architectureSection: {
        title: '核心模組與功能職責',
        description: '以最小化依賴完成命令列參數解析、HTTP 通訊與領域資料格式化三個階段。',
        kind: 'table',
        columns: ['功能層級', '採用模組 / 機制', '處理職責與輸出形式'],
        rows: [
          ['命令列參數解析', 'argparse', '接收目標 URL 與參數旗標，提供標準 --help 用法說明'],
          ['HTTP 請求與回應', 'urllib.request / urllib.error', '發送標準 GET 請求，讀取 HTML 原始碼或 API JSON 字串'],
          ['例外防呆處理', 'try / except 攔截', '針對格式錯誤 URL、DNS 失敗或 HTTP 狀態異常回傳可讀錯誤提示'],
          ['MLB 領域解析器', 'json 結構過濾', '偵測 MLB Schedule API 回應，擷取客隊、主隊、球場與比賽狀態格式化輸出']
        ]
      },
      highlights: [
        {
          title: '零外部套件依賴（Zero Dependencies）',
          detail: '完全使用 Python 內建 urllib 與 argparse，不需 pip install 即可跨平台執行，建立最小可行 CLI 設計習慣。'
        },
        {
          title: '無效網址與連線異常防呆',
          detail: '遇到非法 URL scheme、無效主機或連線逾時皆妥善捕捉例外並印出清楚診斷訊息，防止程式直接崩潰。'
        },
        {
          title: 'API 資料降噪與領域排版',
          detail: '將巢狀深、鍵值繁雜的 MLB statsapi JSON 轉換為單行可讀的「客場 VS 主場 | 地點 | 狀態」純文字播報格式。'
        }
      ],
      quickStart: {
        note: '於 HW1 目錄下直接以 Python 執行，無需額外安裝套件。',
        blocks: [
          {
            label: '抓取 MLB 賽程 API 並自動解析',
            lang: 'bash',
            code: `cd HW1
python my_curl.py "https://statsapi.mlb.com/api/v1/schedule?sportId=1&teamId=119&date=2026-09-11"`
          }
        ]
      }
    },

    // =========================================================================
    // HW2
    // =========================================================================
    {
      id: 'hw2',
      code: 'HW2',
      cardIndex: '02',
      group: 'homework',
      shortName: '大學校務資訊系統',
      shortTitle: '大學校務資訊系統',
      stageTag: '全端系統',
      slideBullets: [
        'Flask 3.0 + SQLite 打造 7 支 REST API 與 6 張關聯資料表',
        '原生 JS 樣板與 React 18 雙前端對照，實作學生／管理員分流',
        '涵蓋重複選課檢查、名額控管、軟刪除退選與防重複審核'
      ],
      speakerCue: '「HW2 進到全端開發，我用 Flask 配 SQLite 做了一套校務系統，同時寫了原生 JS 跟 React 雙版本前端來對照。重點放在真實業務的防呆，像是選課名額控管、退選用軟刪除保留紀錄，還有防止管理員重複審核假單。」',
      coverSrc: 'assets/hw2-02.png',
      categoryTag: '全端',
      fullTitle: 'HW2 — 大學校務資訊系統（Flask + SQLite + 雙前端實作）',
      oneLiner: '涵蓋身分分流登入、個人星期課表、線上加退選與學生請假／管理員審核流程的完整 RESTful 全端系統。',
      techTags: ['Flask 3.0', 'SQLite', 'flask-cors', 'RESTful API', '原生 JS', 'React 18 + axios'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW2',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW2/README.md',
      links: [],
      overviewParagraphs: [
        '本專案以 Flask 3.0 與 SQLite 建構完整校務資訊系統後端，並同時提供「Flask 內建 Jinja2 樣板＋原生 JavaScript」以及「獨立 React 18 + axios 對照版前端」兩種實作，完整驗證前後端分離與 RESTful API 設計原則。系統首次啟動時會由 init_db.py 自動建立 6 張關聯資料表並寫入種子資料（含測試學生王小明與 4 門 CS 課程），達到開箱即測的部署體驗。',
        '業務流程完整覆蓋校園高頻情境：帳號登入依 role 自動分流學生與管理員介面；學生可查詢指定學期（CURRENT_SEMESTER = 113-1）已選上課程並繪製星期課表、執行即時名額控管的線上加退選，以及提交涵蓋病假／事假／公假／喪假／其他的電子假單；管理員則於專屬後台檢視所有待審核假單，一鍵完成「已批准」或「退回」簽核作業。'
      ],
      visualType: 'screenshots',
      screenshots: [
        {
          src: 'assets/hw2-01.png',
          title: '學生帳號登入畫面',
          caption: '透過 POST /api/login 進行驗證，依 role（student / admin）自動導向對應權限介面。'
        },
        {
          src: 'assets/hw2-02.png',
          title: '個人星期課表查詢',
          caption: '依 student_id 與 semester（113-1）查詢已選上課程，自動繪製個人每週課表。'
        },
        {
          src: 'assets/hw2-03.png',
          title: '線上加退選 — 加選前狀態',
          caption: '列出可選修之 CS101～CS401 課程清單、學分、授課教師與即時已選／上限名額。'
        },
        {
          src: 'assets/hw2-04.png',
          title: '線上加退選 — 加選成功更新',
          caption: '通過重複選課與名額檢查後寫入 course_enrollments，並同步更新已選人數與課表。'
        },
        {
          src: 'assets/hw2-05.png',
          title: '學生線上請假表單',
          caption: '支援病假、事假、公假、喪假與其他假別填寫，填妥事由與日期後透過 POST /api/leave 提交。'
        },
        {
          src: 'assets/hw2-06.png',
          title: '假單送出與狀態追蹤',
          caption: '送出後的假單狀態預設為「審核中」，即時回饋提交紀錄供學生追蹤進度。'
        },
        {
          src: 'assets/hw2-07.png',
          title: '管理員後台登入分流',
          caption: '使用 admin 帳號登入後進入管理員專屬審核後台，與一般學生功能嚴格區隔。'
        },
        {
          src: 'assets/hw2-08.png',
          title: '管理員待審核假單清單',
          caption: '透過 GET /api/admin/leaves 載入所有狀態為「審核中」之學生假單明細。'
        },
        {
          src: 'assets/hw2-09.png',
          title: '一鍵審核批准完成',
          caption: '呼叫 PUT /api/admin/leaves/<id> 更新為「已批准」，並鎖定狀態防止重複審核。'
        }
      ],
      architectureSection: {
        title: 'RESTful API 規格與 SQLite 資料表設計',
        description: '後端透過 Flask Blueprint 拆分 auth.py、schedule.py、leave.py 三大路由模組，共對接 7 支核心 API 與 6 張 SQLite 資料表。',
        kind: 'dual-tables',
        primaryTitle: 'RESTful API 端點一覽',
        primaryColumns: ['HTTP 方法', '端點路徑', '核心功能與驗證規則'],
        primaryRows: [
          ['POST', '/api/login', '驗證帳號密碼並回傳角色身分 role（student / admin）'],
          ['GET', '/api/schedule?student_id=&semester=', '撈取該學期狀態為「已選上」的個人課程繪製課表'],
          ['POST', '/api/enroll', '線上加選課程，執行同人同課重複檢查與 max_capacity 名額檢核'],
          ['DELETE', '/api/enroll', '退選課程，採軟刪除將狀態更新為「退選」並釋放名額'],
          ['POST', '/api/leave', '學生送出請假單，初始狀態設為「審核中」'],
          ['GET', '/api/admin/leaves', '管理員列出所有待審核請假單清單'],
          ['PUT', '/api/admin/leaves/<id>', '管理員執行「已批准」或「退回」簽核，禁止二次審核']
        ],
        secondaryTitle: 'SQLite 資料表結構（backend/data/university.db）',
        secondaryColumns: ['資料表名稱', '用途與關鍵欄位'],
        secondaryRows: [
          ['students', '學生基本資料主檔（預設種子學生：王小明 A123456789）'],
          ['courses', '課程主檔（含 CS101～CS401、max_capacity 與 current_enrolled 名額控管）'],
          ['course_enrollments', '選課歷程表，透過 status 區分「已選上／退選」完整保存軌跡'],
          ['grades', '學生各學期修課成績紀錄表'],
          ['leave_requests', '請假單資料表，追蹤「審核中／已批准／退回」簽核狀態'],
          ['users', '系統帳號與角色表（測試帳密：student/123456、admin/123456）']
        ]
      },
      highlights: [
        {
          title: '重複選課與名額雙重把關',
          detail: '加選前檢查同一學生、同一課程與同學期是否已選上，並檢核 current_enrolled >= max_capacity 防止超額加選。'
        },
        {
          title: '軟刪除（Soft Delete）退選機制',
          detail: '退選不直接 DELETE 資料列，而是將 status 標記為「退選」，完整保留歷史選課稽核紀錄且阻擋重複退選。'
        },
        {
          title: '假單審核狀態機防呆',
          detail: '已進入終態（「已批准」或「退回」）的假單不可重複審核，避免管理員誤點導致狀態覆寫。'
        },
        {
          title: '雙前端架構對照與零手動建庫',
          detail: '同時提供 Flask 原生 JS 樣板與 React 18 + axios 對照實作，且 backend/app.py 啟動即自動執行 init_db.py 建表灌入種子資料。'
        }
      ],
      quickStart: {
        note: '先啟動 Flask 後端（http://localhost:5000）；測試帳號為 student / 123456 與 admin / 123456。',
        blocks: [
          {
            label: '1. 啟動 Flask 後端（自動建立 SQLite 與測試資料）',
            lang: 'bash',
            code: `cd HW2/backend
pip install -r requirements.txt
python app.py`
          },
          {
            label: '2. 啟動 React 18 對照版前端（選用，開啟於 http://localhost:3000）',
            lang: 'bash',
            code: `cd HW2/frontend
npm install
npm start`
          }
        ]
      }
    },

    // =========================================================================
    // HW3
    // =========================================================================
    {
      id: 'hw3',
      code: 'HW3',
      cardIndex: '03',
      group: 'homework',
      shortName: 'NBA Tracker 桌面應用',
      shortTitle: 'NBA Tracker 即時追蹤桌面端',
      stageTag: '桌面與 CI',
      slideBullets: [
        '純標準庫 Tkinter 七分頁介面，含背景執行緒與置頂迷你小窗',
        '自繪 Canvas 賽季走勢與 2,000 次蒙地卡羅季後賽晉級模擬',
        '內建離線快照回放、47 項離線測試與 GitHub Actions 自動打包'
      ],
      speakerCue: '「HW3 是我自己很常開來用的 NBA 桌面追蹤工具，一樣堅持純標準庫不裝額外套件。除了即時比分跟戰績，我用 Canvas 自繪勝率走勢和蒙地卡羅季後賽機率模擬，還寫了 47 個離線測試跟 GitHub Actions 自動打包成 exe，甚至錄了離線快照，確保上台展示就算斷網也能正常跑。」',
      coverSrc: 'assets/hw3-01.png',
      categoryTag: '桌面 / CI',
      fullTitle: 'HW3 — NBA Tracker 零依賴桌面即時追蹤工具與自動化 CI',
      oneLiner: '純 Python 標準函式庫 + Tkinter 打造的七分頁 NBA 桌面監控工具，含 WinRT 推播、蒙地卡羅模擬、離線快照與 GitHub Actions CI。',
      techTags: ['Python 3.10+', 'Tkinter / ttk', 'ESPN API', 'WinRT Toast', 'unittest (47 tests)', 'GitHub Actions', 'PyInstaller'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW3',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW3/README.md',
      links: [
        { label: 'GitHub Actions CI ↗', url: 'https://github.com/Chifeng-chiu/_se/actions/workflows/hw3.yml', kind: 'github' }
      ],
      overviewParagraphs: [
        'NBA 賽程、戰績與逐場數據雖可透過免費無需金鑰的 ESPN 公開 API 取得，但日常看球痛點在於「不想反覆開瀏覽器搜尋、不想錯過關鍵開賽與完賽時刻、關注兩隊互打時通知容易誤報」。NBA Tracker 將公開 API 轉化為個人化桌面事件通知服務，只使用 Python 3.10+ 標準函式庫與內建 Tkinter，無需 pip install 即可執行，並宣告 Per-Monitor V2 高 DPI 適配，在 4K 投影環境下依然銳利清晰。',
        '系統完整實作七大功能分頁、可拖曳置頂的迷你比分小工具、背景執行緒非阻塞刷新（Queue 排水機制）、Canvas 自繪賽季勝率折線與淨勝分長條圖、以及 2,000 次蒙地卡羅季後賽晉級機率模擬。工程面上更導入分層架構（nba_api / alerts / settings / system / widget）、離線快照錄製回放機制（record_demo.py + demo_offline.py）、47 項離線 unittest + mock 單元測試，以及 GitHub Actions 自動測試與 PyInstaller Windows .exe 打包管線。'
      ],
      visualType: 'screenshots',
      screenshots: [
        {
          src: 'assets/hw3-01.png',
          title: '1. 比分明細主畫面',
          caption: '顯示指定日期所有比賽卡片，關注隊伍自動置頂並以 ★ 與橙色外框標記，依勝負狀態為比分上色。'
        },
        {
          src: 'assets/hw3-02.png',
          title: '2. 單場數據（Box Score）與逐球文字直播',
          caption: '客主兩隊逐人 14 項數據（MIN/PTS/FG/3PT/FT/REB/AST/TO/STL/BLK/OREB/DREB/PF/+/-），欄位可點擊排序、合計列固定置頂，並支援雙擊球員開啟球員卡。'
        },
        {
          src: 'assets/hw3-03.png',
          title: '3. 全聯盟／東西區球隊戰績榜',
          caption: '支援全聯盟／東區／西區篩選與欄位排序，背景下載並快取 30 隊官方隊徽顯示於清單左側。'
        },
        {
          src: 'assets/hw3-04.png',
          title: '4. 賽季走勢與蒙地卡羅季後賽模擬',
          caption: '純 Tkinter Canvas 自繪累積勝率折線圖與單場淨勝分長條圖，頂部即時計算 2,000 次蒙地卡羅模擬晉級機率。'
        },
        {
          src: 'assets/hw3-05.png',
          title: '5. 置頂迷你比分小工具',
          caption: '釘在桌面角落的精簡置頂視窗，只顯示關注隊伍即時比分，支援自由拖曳與雙擊快速返回主視窗。'
        }
      ],
      architectureSection: {
        title: '七大功能分頁與分層模組架構',
        description: '資料抓取（nba_api.py）與狀態比對引擎（alerts.py）完全解耦，可無痛替換為 CPBL 等其他聯賽 API。',
        kind: 'dual-tables',
        primaryTitle: '主視窗七大分頁與附屬功能',
        primaryColumns: ['分頁 / 元件', '核心功能亮點'],
        primaryRows: [
          ['比分明細', '日期前後切換、關注隊伍置頂標 ★、開賽倒數、一鍵開啟單場數據'],
          ['單場數據', '逐人 14 項數據表可點擊排序、球隊合計列置頂、逐球事件文字直播（可只看得分）、雙擊開球員卡'],
          ['未來賽程', '預覽未來 1～14 天賽程清單，支援僅顯示關注隊伍'],
          ['球隊戰績', '全聯盟／東區／西區切換、30 隊官方 Logo 本機快取、點擊表頭排序'],
          ['球隊詳情', '陣容名單（背號、位置、身高體重、學院、傷兵紅字標示）、近期戰績、一鍵加關注'],
          ['賽季走勢', 'Canvas 自繪累積勝率折線與單場淨勝分長條圖＋ 2,000 次蒙地卡羅季後賽機率'],
          ['設定與迷你小工具', '多選關注隊伍、通知與刷新間隔（15～600 秒）、winreg 開機自動啟動、置頂可拖曳小窗']
        ],
        secondaryTitle: '專案分層檔案與測試／CI 結構',
        secondaryColumns: ['檔案 / 流程', '技術說明'],
        secondaryRows: [
          ['main.py / widget.py', '七分頁主視窗、背景 worker thread + queue.Queue 排水、TTL Cache 與置頂迷你小工具'],
          ['nba_api.py / alerts.py', 'ESPN API 資料層（20 秒逾時包裝 NBAError）與前後快照狀態機通知比對引擎'],
          ['settings.py / system.py', 'settings.json / state.json 暫存檔原子置換、PowerShell WinRT Toast 與 HKCU Run 開機啟動'],
          ['demo_offline.py / record_demo.py', '錄製 ~20 支 ESPN API 快照至 demo_data/，課堂展示完全不依賴現場網路'],
          ['tests/ & .github/workflows/hw3.yml', '47 個免聯網 unittest + mock 測試；push/PR 自動跑測，push main 自動用 PyInstaller 產出 Windows exe']
        ]
      },
      highlights: [
        {
          title: '狀態機不重複推播與平手異常防呆',
          detail: 'alerts.detect() 僅在比賽狀態真正切換或首次進入開賽前 20 分鐘才觸發通知；NBA 絕無平手，遇平手資料即視為異常不誤報勝負；未開賽場次以 has_score 區分，不誤畫成 0-0。'
        },
        {
          title: '縮寫正規化與設定值原子安全讀寫',
          detail: '透過 ABBR_ALIASES 與 canon() 統一處理 ESPN 特殊縮寫（GSW→GS、PHO→PHX、UTA→UTAH）；settings._normalize() 雙端 clamp 並用「暫存檔 + 置換」防止寫檔中斷損毀 JSON。'
        },
        {
          title: '非阻塞背景執行緒與防舊快取覆蓋',
          detail: '所有網路 I/O 在 worker thread 執行，結果透過 queue.Queue 由主執行緒 _drain() 更新 UI，並以日期戳記比對避免快速切換日期時舊回應蓋掉新畫面。'
        },
        {
          title: 'PowerShell 單引號跳脫防注入',
          detail: '透過 WinRT Toast 呼叫 PowerShell 推播時，以 _ps() 將文字包成單引號字面值並轉義單引號，杜絕隊名或球員姓名含撇號時發生指令注入。'
        }
      ],
      quickStart: {
        note: '需 Python 3.10+ 與 Windows 10+（通知與開機啟動用 Windows API），免 pip install。',
        blocks: [
          {
            label: '啟動 NBA Tracker 主程式（或離線展示模式）',
            lang: 'bash',
            code: `cd HW3
python main.py
# 或執行離線快照展示（免連網，內含自動播放完賽通知）
python demo_offline.py`
          },
          {
            label: '執行 47 項免聯網單元測試與整合／邊界測試',
            lang: 'bash',
            code: `cd HW3
python -m unittest discover -s tests -v
python 測試_整合.py
python 測試_邊界.py`
          }
        ]
      }
    },

    // =========================================================================
    // HW4
    // =========================================================================
    {
      id: 'hw4',
      code: 'HW4',
      cardIndex: '04',
      group: 'homework',
      shortName: 'Git 協作工作流實戰',
      shortTitle: 'Git 團隊協作與 PR 工作流',
      stageTag: '協作流程',
      slideBullets: [
        '完整演練 Branch → Commit → PR #1 Merge 企業標準版控鏈',
        '以 gh api 精準診斷 Org 私有專案 Fork 權限並 PATCH 解鎖',
        '掌握跨帳號 Fork 分歧歷史整理與 git pull --rebase 同步'
      ],
      speakerCue: '「HW4 練習團隊協作的標準 Git 流程。從開分支、發 PR 合併回 main，到跨帳號 Fork。過程中遇到 Organization 私有專案沒開 Fork 權限，我直接用 gh api 查設定並下 PATCH 指令解鎖，把整個排錯流程都文件化下來。」',
      categoryTag: 'Git',
      fullTitle: 'HW4 — Git 分支、合併、Organization Fork 與 Pull Request 實作紀錄',
      oneLiner: '完整演練企業級 Git 協作全流程（Branch → Commit → PR Merge → Org Private Fork 權限除錯 → Rebase 同步）。',
      techTags: ['Git', 'GitHub CLI (gh)', 'Branch / Merge', 'Organization Fork', 'Pull Request', 'REST API Patch'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW4',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW4/README.md',
      links: [
        { label: 'GitHub 組織 Repo ↗', url: 'https://github.com/feng-organization/my-test', kind: 'github' },
        { label: 'GitHub PR #1 ↗', url: 'https://github.com/feng-organization/my-test/pull/1', kind: 'github' }
      ],
      overviewParagraphs: [
        '現代軟體工程極度仰賴可稽核的團隊版控流程。本作業以真實 GitHub Organization 專案 feng-organization/my-test 作為上游母專案，完整實戰並驗證「開立功能分支（developGitBranch）→ 提交變更 → 發起並合併 Pull Request #1 → 跨帳號 Fork 至個人空間（Chifeng-chiu/my-test）→ 解決分歧歷史並推進變更」四大核心協作環節。',
        '實作過程中更遭遇真實企業團隊常見的權限阻擋：在 Organization 內嘗試 Fork 私有專案時按鈕無反應。透過 GitHub CLI（gh api）查詢 Org 策略欄位 members_can_fork_private_repositories，精準定位原因並以 Org Admin 權限呼叫 PATCH API 解鎖，完整記錄每個 commit hash、PR 合併時間戳記與本地分歧處理指令。'
      ],
      visualType: 'terminal',
      terminalDemo: {
        filename: 'powershell — Git & GitHub CLI (gh) 實戰稽核紀錄',
        badge: 'Git Workflow & gh API',
        tabs: [
          {
            label: '1. Branch & PR #1 合併歷史',
            lang: 'powershell',
            code: `# 從 main (c43d9b3) 開出 developGitBranch 並推送 gitBranch.md
git clone git@github.com:feng-organization/my-test.git
cd my-test
git branch developGitBranch
git checkout developGitBranch
git add gitBranch.md
git commit -m "add gitBranch.md"        # Commit: 343fc98
git push -u origin developGitBranch

# 建立並合併 Pull Request #1（mergedAt: 2026-10-02T02:41:36Z）
gh pr create --repo feng-organization/my-test --base main --head developGitBranch --title "add gitBranch.md" --body ""
gh pr merge 1 --repo feng-organization/my-test --merge

# 母專案 main 最終歷史鏈：
# c43d9b3 Initial commit
#   -> 343fc98 add gitBranch.md
#   -> 29eb839 Merge pull request #1 from feng-organization/developGitBranch`
          },
          {
            label: '2. Org Private Fork 權限排錯與驗證',
            lang: 'powershell',
            code: `# 診斷：為何無法 Fork 組織私有 repo？
gh api orgs/feng-organization --jq '.members_can_fork_private_repositories'
# => false

# 解法：透過 gh api PATCH 開啟組織成員 Fork 私有儲存庫權限
gh api -X PATCH orgs/feng-organization -f members_can_fork_private_repositories=true
gh api orgs/feng-organization --jq '.members_can_fork_private_repositories'
# => true

# 驗證 Fork 至個人帳號 Chifeng-chiu/my-test 成功
gh repo view Chifeng-chiu/my-test --json nameWithOwner,isFork,parent --jq .
# => isFork=true, parent=feng-organization/my-test`
          }
        ],
        note: '所有 Commit SHA、PR #1 紀錄與 gh api 查驗輸出皆直接取自 HW4/README.md 實測紀錄。'
      },
      architectureSection: {
        title: '四大協作里程碑與實際驗證證據',
        description: '每一步操作皆以 GitHub REST API（gh api / gh pr view / gh repo view）取得客觀狀態作為完成證據。',
        kind: 'table',
        columns: ['協作階段', '目標儲存庫 / 分支', '實際 Commit / PR 與 API 驗證結果'],
        rows: [
          ['1. 分支（Branch）', 'feng-organization/my-test @ developGitBranch', '起點 c43d9b3 → 新增 gitBranch.md（343fc98）；gh api 驗證存在 main 與 developGitBranch'],
          ['2. 合併（Merge）', 'developGitBranch → main', '於 main 產生合併提交 29eb839（Merge pull request #1），保留完整分支脈絡'],
          ['3. 分岔（Fork）', 'Chifeng-chiu/my-test', '透過 PATCH 啟用 members_can_fork_private_repositories=true，驗證 isFork=true'],
          ['4. 拉取請求（PR）', 'PR #1 (2026-10-02T02:41:36Z)', 'gh pr view 1 驗證僅變更 gitBranch.md；Fork 端已建立 Chifeng-chiuFork.md（38eecee）待 rebase 推送']
        ]
      },
      highlights: [
        {
          title: '以 API 精準診斷 Organization 權限阻擋',
          detail: '面對 GitHub 介面按下 Fork 無反應時，直接透過 gh api 查出 Org 層級停用 private fork，並以自動化 PATCH 修正設定。'
        },
        {
          title: '掌握跨組織 Fork 限制與分歧 Rebase 策略',
          detail: '明確記錄 GitHub 不允許 Fork 回同一個 Org 的規則，並針對本地 Chifeng-chiuFork.md（38eecee）與 origin/main（29eb839）分歧整理出 git pull --rebase 同步指令。'
        },
        {
          title: '命令列與網頁操作等價對照',
          detail: '同時紀錄 GitHub Web UI 操作與等價的 git / gh CLI 指令，並註記排除測試誤建之巢狀目錄 HW4/my-test/my-test/，維持作業邊界清晰。'
        }
      ],
      quickStart: {
        note: '重現分支開發、PR 建立與 Fork 分歧整理之核心指令：',
        blocks: [
          {
            label: '分支建立、PR 合併與 Fork 端 Rebase 同步指令',
            lang: 'powershell',
            code: `# 開立功能分支並提交
git checkout -b developGitBranch
git add gitBranch.md ; git commit -m "add gitBranch.md"
git push -u origin developGitBranch

# Fork 端有 diverged 提交時以 rebase 整理歷史後推送
git pull --rebase origin main
git push origin main`
          }
        ]
      }
    },

    // =========================================================================
    // HW5
    // =========================================================================
    {
      id: 'hw5',
      code: 'HW5',
      cardIndex: '05',
      group: 'homework',
      shortName: 'Docker 五容器微服務',
      shortTitle: 'Docker 五容器微服務架構',
      stageTag: '微服務',
      slideBullets: [
        'Docker Compose 編排 Nginx、Node、FastAPI、PostgreSQL、Adminer',
        '透過內部 app-network 最小化對外暴露面並統一反向代理',
        '整合 psutil 即時 CPU/RAM 監控、留言 CRUD 與 pgdata 持久化'
      ],
      speakerCue: '「HW5 用 Docker Compose 一次編排五個容器，透過內部網路隔離，對外只開 Nginx 8080 統一做反向代理——把系統資源監控導給 Python FastAPI，留言板 CRUD 導給 Node.js，資料存進有掛 Volume 的 PostgreSQL，還附了 Adminer 方便管理。」',
      coverSrc: 'assets/hw5-01.png',
      categoryTag: 'Docker',
      fullTitle: 'HW5 — Docker Compose 五容器微服務架構與即時監控平台',
      oneLiner: '透過自訂 Bridge Network 編排 Nginx、Node.js、FastAPI、PostgreSQL 與 Adminer 五容器，整合反向代理、留言 CRUD 與資源監控。',
      techTags: ['Docker Compose', 'Nginx (Alpine)', 'Node.js 20 + Express', 'Python 3.11 + FastAPI', 'PostgreSQL 15', 'Adminer', 'psutil'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW5',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW5/README.md',
      links: [],
      overviewParagraphs: [
        '為解決傳統開發「在我電腦上可以跑，換台機器部署就失敗」的環境漂移問題，本專案系統性整理 Docker 三大核心概念（Image 映像檔、Container 容器、Volume 持久化資料卷），並使用 Docker Compose 編排一套真實運作的五容器微服務架構。所有服務透過獨立自訂網路 app-network 進行內部 DNS 通訊，對外僅暴露最小必要連接埠。',
        '架構以 Nginx（:8080）作為統一入口，提供互動式 Web UI 並依路由規則將 /api/python/* 反向代理至 Python FastAPI 系統監控服務（psutil 即時回報 CPU%、Memory%、Hostname 與 Uptime，前端每 3 秒輪詢更新），將 /api/* 反向代理至 Node.js 20 Express 後端執行留言板完整 CRUD，資料持久化寫入掛載 pgdata Volume 的 PostgreSQL 15，並附帶 Adminer（:8081）網頁後台即時檢視資料表。'
      ],
      visualType: 'hw5-microservices',
      interactiveConfig: {
        networkName: 'app-network (Docker Bridge Network)',
        nodes: [
          {
            id: 'nginx',
            name: 'nginx_proxy',
            role: '靜態前端 & 反向代理閘道',
            image: 'nginx:alpine',
            port: '8080:80（對外暴露）',
            color: '#2563EB',
            routes: ['/ → 靜態 Web UI (nginx/index.html)', '/api/python/* → http://python:8000', '/api/* → http://backend:3000'],
            description: '作為系統單一入口閘道，提供 4 狀態卡片與留言板前端頁面，統一分派跨語言 API 請求並避免瀏覽器 CORS 問題。'
          },
          {
            id: 'node',
            name: 'node_backend',
            role: '留言板 CRUD 微服務',
            image: './backend (node:20-alpine)',
            port: '內部 3000（僅內部網路可達）',
            color: '#16A34A',
            routes: ['GET /api/status（Node 版本 + DB 時間）', 'GET / POST /api/messages', 'PUT / DELETE /api/messages/:id'],
            description: '以 Express + pg 驅動實作留言板完整新增、查詢（最新 20 筆）、修改與刪除 API，直接連通 PostgreSQL。'
          },
          {
            id: 'python',
            name: 'python_api',
            role: '系統資源監控微服務',
            image: './python (python:3.11-slim)',
            port: '內部 8000（僅內部網路可達）',
            color: '#7C3AED',
            routes: ['GET /api/python/health → {"status":"ok"}', 'GET /api/python/status → CPU% / Memory% / Hostname / Uptime'],
            description: '採用 FastAPI + Uvicorn + psutil 擷取容器即時硬體與執行時間指標，支撐前端每 3 秒自動刷新的效能進度條。'
          },
          {
            id: 'postgres',
            name: 'postgres_db',
            role: '關聯式資料庫（持久化）',
            image: 'postgres:15-alpine',
            port: '內部 5432（掛載 pgdata Volume）',
            color: '#0284C7',
            routes: ['資料庫：mydb / 使用者：myuser', '資料表：messages (id / content / created_at)'],
            description: '以輕量 Alpine 版 PostgreSQL 15 儲存留言資料，掛載具名資料卷 pgdata 確保容器重建或移除後資料不遺失。'
          },
          {
            id: 'adminer',
            name: 'db_adminer',
            role: '資料庫管理 Web 後台',
            image: 'adminer',
            port: '8081:8080（管理後台）',
            color: '#D97706',
            routes: ['連線伺服器：db（Docker 內部 DNS）', 'Web UI 頂部提供「開啟 Adminer」直連按鈕'],
            description: '輕量化資料庫管理介面，可於 http://localhost:8081 登入 PostgreSQL 直接檢視、查詢與除錯 messages 資料表。'
          }
        ]
      },
      screenshots: [
        {
          src: 'assets/hw5-01.png',
          title: '系統實際運行展示 1 — 四服務即時狀態監控',
          caption: '於 http://localhost:8080 同時監控 Nginx、Node.js、Python API（含每 3 秒更新之 CPU / Memory 進度條）與 PostgreSQL 狀態。'
        },
        {
          src: 'assets/hw5-02.png',
          title: '系統實際運行展示 2 — 留言板 CRUD 互動',
          caption: '透過 Nginx 反向代理呼叫 Node.js API，完成留言新增、線上編輯（PUT）與刪除（DELETE）並寫入資料庫。'
        },
        {
          src: 'assets/hw5-03.png',
          title: '系統實際運行展示 3 — 多容器運作與 Adminer 檢視',
          caption: '驗證五容器健康啟動與資料持久化，並可透過 Adminer（:8081）即時稽核 PostgreSQL 內的 messages 資料表。'
        }
      ],
      architectureSection: {
        title: '微服務 API 契約與容器編排規格',
        description: '透過 Nginx 統一對外提供單一 Origin，內部由雙語系後端各自處理擅長的業務與監控任務。',
        kind: 'table',
        columns: ['方法', '經 Nginx 存取路徑', '代理目標服務', '功能說明'],
        rows: [
          ['GET', '/api/status', 'node_backend:3000', '健康檢查：回傳 Node.js 版本與 PostgreSQL 目前時間'],
          ['GET', '/api/messages', 'node_backend:3000', '取得最新 20 筆留言紀錄'],
          ['POST', '/api/messages', 'node_backend:3000', '新增留言（JSON body: {"content": "..."}）'],
          ['PUT', '/api/messages/:id', 'node_backend:3000', '修改指定 ID 留言內容'],
          ['DELETE', '/api/messages/:id', 'node_backend:3000', '刪除指定 ID 留言'],
          ['GET', '/api/python/health', 'python_api:8000', 'Python 微服務存活探測（{"status":"ok"}）'],
          ['GET', '/api/python/status', 'python_api:8000', '即時回傳 Python 版本、hostname、CPU%、Memory% 與 uptime']
        ]
      },
      highlights: [
        {
          title: '最小暴露面與內部 Bridge Network 隔離',
          detail: 'Node.js（3000）、FastAPI（8000）與 PostgreSQL（5432）皆不直接暴露於主機連接埠，僅透過自訂 app-network 內部通訊，統一由 Nginx（8080）代理進出。'
        },
        {
          title: 'Alpine 輕量映像與 .dockerignore 優化',
          detail: '全面選用 nginx:alpine、node:20-alpine、python:3.11-slim 與 postgres:15-alpine，並為前後端撰寫 .dockerignore 排除 node_modules 與 __pycache__。'
        },
        {
          title: 'Volume 持久化與單一服務熱重建',
          detail: 'PostgreSQL 掛載 pgdata Volume 防止資料隨容器銷毀；調整 nginx.conf 或 index.html 時僅需 --force-recreate nginx 即可秒級生效。'
        }
      ],
      quickStart: {
        note: '啟動後可開啟 Web 介面 http://localhost:8080 與 Adminer 後台 http://localhost:8081（伺服器填 db / 帳號 myuser / 密碼 mypassword / 資料庫 mydb）。',
        blocks: [
          {
            label: '一鍵建置並啟動五容器微服務系統',
            lang: 'bash',
            code: `cd HW5
docker compose up -d --build
docker compose ps`
          },
          {
            label: 'API 健康檢查與 CRUD 驗證指令',
            lang: 'bash',
            code: `curl http://localhost:8080/api/status
curl http://localhost:8080/api/python/status
curl http://localhost:8080/api/messages
# 停止並清除所有容器與網路
docker compose down`
          }
        ]
      }
    },

    // =========================================================================
    // HW6
    // =========================================================================
    {
      id: 'hw6',
      code: 'HW6',
      cardIndex: '06',
      group: 'homework',
      shortName: 'TestPulse Omni 測試平台',
      shortTitle: 'TestPulse Omni 自動化測試平台',
      stageTag: '測試沙箱',
      slideBullets: [
        '單頁儀表板整合單元、API 鏈、E2E、壓測、資安與視覺回歸',
        '單元測試採無網路、cap_drop=ALL、256MB、5 秒強殺 Docker 沙箱',
        '以 SHA-256 隔離視覺 Baseline 並加 async lock 防止競態衝突'
      ],
      speakerCue: '「HW6 我把軟體工程常見的六種測試整合成一個單頁測試平台，包含單元測試、API 整合鏈、Playwright E2E、壓測、資安跟視覺回歸。最特別的是單元測試我用 Docker SDK 動態開一個無網路、限記憶體跟 5 秒強制終止的隔離沙箱，防止跑壞主機。」',
      categoryTag: '測試',
      fullTitle: 'HW6 — TestPulse Omni 全方位六合一自動化軟體測試平台',
      oneLiner: '整合單元沙箱、API 整合鏈、Playwright E2E、非同步壓測、資安掃描與像素視覺回歸的單頁企業級測試儀表板。',
      techTags: ['FastAPI', 'Docker SDK Sandbox', 'pytest', 'Playwright Chromium', 'httpx.AsyncClient', 'Pillow', 'SQLAlchemy / SQLite', 'Monaco Editor + Chart.js'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW6',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW6/README.md',
      links: [],
      overviewParagraphs: [
        'TestPulse Omni 是一套為軟體工程全生命週期打造的六合一自動化測試平台，將單元測試、多步驟整合測試、瀏覽器端對端（E2E）測試、高併發效能壓測、Web 資安無害探測與 UI 視覺回歸比對整合於單一 Web 儀表板中。前端結合 Monaco Editor 程式碼編輯器與 Chart.js 效能雙軸圖表；後端則以 FastAPI + SQLAlchemy + SQLite 統籌執行引擎，並將所有執行歷程與報告寫入 test_history 資料表供查詢與統計。',
        '平台最核心的工程亮點在於「高安全性隔離與真實場景防呆」：單元測試並非直接於主機 eval 程式碼，而是透過 Docker SDK 動態建立 testpulse-pytest:latest 一次性容器，嚴格施以無網路、無 capabilities、nobody 使用者、256MB 記憶體、0.5 CPU 與 5 秒逾時強殺限制；視覺回歸更以 SHA-256 雜湊隔離不同 viewport 的 Baseline，並加上 async lock 避免初次建立基準圖時的競態條件。'
      ],
      visualType: 'hw6-testpulse',
      screenshots: [
        {
          src: 'assets/hw6-01.png',
          title: '01｜TestPulse Omni 儀表板初始總覽',
          caption: '啟動後主控台與 API 健康狀態總覽，提供六大測試模組快速切換入口。'
        },
        {
          src: 'assets/hw6-02.png',
          title: '02｜單元測試（Docker 隔離沙箱實測）',
          caption: '於 Monaco Editor 撰寫解法與 pytest，在無網路、限時隔離容器內執行並回傳結果。'
        },
        {
          src: 'assets/hw6-03.png',
          title: '03｜整合測試（多步驟 API 鏈實測）',
          caption: '串聯多支 API 請求並動態提取變數與執行斷言驗證，呈現逐步驟狀態與回應明細。'
        },
        {
          src: 'assets/hw6-04.png',
          title: '04｜E2E 端對端瀏覽器測試（Playwright）',
          caption: '驅動無頭 Chromium 驗證標題、元素選取器與互動，彙整檢查項目與全頁截圖。'
        },
        {
          src: 'assets/hw6-05.png',
          title: '05｜非同步效能壓測與 Chart.js 趨勢圖',
          caption: '以 10 併發、50 總請求壓測 /api/health，視覺化呈現 RPS 與延遲分佈曲線。'
        },
        {
          src: 'assets/hw6-06.png',
          title: '06｜Web 資安無害探測與標頭稽核',
          caption: '針對目標端點掃描 HTTP 安全標頭、CORS 與常見風險項目並輸出分級建議。'
        },
        {
          src: 'assets/hw6-07.png',
          title: '07｜視覺回歸測試（建立 Baseline 基準圖）',
          caption: '首次執行視覺回歸，以 SHA-256 隔離視窗尺寸並安全鎖定建立基準圖。'
        },
        {
          src: 'assets/hw6-08.png',
          title: '08｜視覺回歸測試（像素差異比對結果）',
          caption: '二次執行與基準圖進行逐像素比對，計算差異比例並產出差異檢視結果。'
        },
        {
          src: 'assets/hw6-09.png',
          title: '09｜歷史執行紀錄列表與報告詳情彈窗',
          caption: '從 SQLite 查詢所有測試歷程，點擊可開啟結構化 JSON 與檢查明細彈窗。'
        },
        {
          src: 'assets/hw6-10.png',
          title: '10｜完整六模組跑完後之總覽統計面板',
          caption: '六大測試全數執行完畢後的主控台即時通過率、歷史次數與狀態統計。'
        },
        {
          src: 'assets/hw6-11.png',
          title: '11｜行動裝置窄視窗 RWD 響應式驗證',
          caption: '窄螢幕視窗下的響應式排版驗證，確認操作表單與報告卡片皆正常折行不破版。'
        }
      ],
      interactiveConfig: {
        sandboxSpecs: [
          { label: '沙箱映像', value: 'testpulse-pytest:latest (python:3.11-slim)' },
          { label: '網路隔離', value: 'network_disabled = True（完全斷網）' },
          { label: '權限降級', value: 'user=65534:65534 · cap_drop=ALL · no-new-privileges' },
          { label: '資源配額', value: '256MB RAM · 0.5 CPU · 64 PIDs · /tmp tmpfs' },
          { label: '檔案傳遞', value: 'Docker API tarball 注入（禁止 host bind mount）' },
          { label: '超時防呆', value: 'wait(timeout=5) → 超時直接 kill() 並回傳 timed_out: true' }
        ],
        modules: [
          {
            num: '01',
            name: '單元測試（Docker 隔離沙箱）',
            engine: 'pytest + Docker SDK',
            endpoint: 'POST /api/tests/unit',
            summary: '將使用者於 Monaco Editor 撰寫的 solution 與 pytest 測試透過 tarball 寫入隔離容器執行，徹底防止惡意程式碼存取宿主機或網路。',
            highlights: [
              '完全不掛載 host 目錄與 Docker socket，避免容器逃逸風險',
              '嚴格限制 256MB RAM、64 PIDs、0.5 CPU 與無網路環境',
              '針對無窮迴圈實作 5 秒強制 kill() 並清楚標示 timed_out'
            ],
            sampleJson: `{
  "code": "def add(a, b):\\n    return a + b\\n",
  "tests": "from solution import add\\n\\ndef test_add():\\n    assert add(2, 3) == 5\\n",
  "timeout_seconds": 5
}`
          },
          {
            num: '02',
            name: '整合測試（多步驟 API 鏈）',
            engine: 'httpx',
            endpoint: 'POST /api/tests/integration',
            summary: '串聯多支 API 請求，支援前一步驟提取 Token 或欄位並以 {{variable}} 動態插值注入後續請求 Header/Body，搭配 12 種斷言運算子。',
            highlights: [
              '支援 {{token}}、{{steps.0.body.user.id}}、{{steps.login.status}} 跨步插值',
              '內建 12 種斷言：eq / ne / gt / gte / lt / lte / contains / not_contains / in / exists / not_exists / regex',
              '支援 stop_on_failure 失敗即停，並自動遮罩（mask）敏感提取變數'
            ],
            sampleJson: `{
  "stop_on_failure": true,
  "steps": [
    { "name": "Login", "method": "POST", "url": "https://api.example.com/login",
      "extract": { "token": "body.token" },
      "assertions": [{ "source": "status", "op": "eq", "value": 200 }] },
    { "name": "Profile", "method": "GET", "url": "https://api.example.com/me",
      "headers": { "Authorization": "Bearer {{token}}" } }
  ]
}`
          },
          {
            num: '03',
            name: 'E2E 端對端瀏覽器測試',
            engine: 'Playwright Chromium',
            endpoint: 'POST /api/tests/e2e',
            summary: '啟動無頭 Chromium 驗證標題、元素選取器、點擊互動、文字內容、最終 URL，同步監聽 Console Error 與 Page Error 並產出全頁截圖。',
            highlights: [
              '可自訂 viewport（預設 1280×720）、wait_until 策略與點擊後等待毫秒數',
              'Docker 映像預裝 fonts-noto-cjk，確保中文網頁截圖字型不亂碼',
              '自動產出 artifacts/e2e/*.png 並回傳逐項 checks 與錯誤清單'
            ],
            sampleJson: `{
  "url": "https://example.com",
  "expected_title": "Example Domain",
  "selector": "h1",
  "click_selector": "a",
  "full_page_screenshot": true,
  "timeout_ms": 15000
}`
          },
          {
            num: '04',
            name: '效能與高併發壓力測試',
            engine: 'httpx.AsyncClient',
            endpoint: 'POST /api/tests/load',
            summary: '以非同步協程發起最高 100 併發、2,000 總請求壓測，精算 RPS、成功率與完整延遲百分位數，並繪製每秒時間軸雙軸圖表。',
            highlights: [
              '精算 min / avg / max / p50 / p90 / p95 / p99 延遲指標',
              '輸出每秒 timeline 資料，前端以 Chart.js 繪製 RPS ＋ 平均延遲雙軸圖',
              '內建安全上限（併發 ≤ 100、總請求 ≤ 2,000）與 min_success_rate 通過門檻'
            ],
            sampleJson: `{
  "url": "https://httpbin.org/get",
  "method": "GET",
  "concurrency": 20,
  "total_requests": 100,
  "min_success_rate": 0.95
}`
          },
          {
            num: '05',
            name: 'Web 資安健康掃描',
            engine: 'httpx',
            endpoint: 'POST /api/tests/security',
            summary: '以純 GET 無害方式檢測 HTTP 安全標頭、Cookie 屬性、CORS 組態、伺服器版本洩漏與 XSS/SQLi 反射特徵，計算 0–100 資安評分與等第。',
            highlights: [
              '完整檢查 CSP、HSTS、X-Content-Type-Options、X-Frame-Options、Referrer/Permissions/COOP 標頭',
              '稽核 Set-Cookie（Secure / HttpOnly / SameSite）與 CORS wildcard + credentials 風險組合',
              '發送 4 組無害 XSS / SQLi 探測 payload 偵測未轉義反射、SQL 錯誤特徵與非預期 5xx'
            ],
            sampleJson: `{
  "url": "https://example.com/?q=test",
  "timeout_seconds": 10
}`
          },
          {
            num: '06',
            name: 'UI 視覺回歸像素比對',
            engine: 'Playwright + Pillow',
            endpoint: 'POST /api/tests/visual',
            summary: '對目標頁面建立 Baseline 截圖，後續回歸比對 RGB 像素差異百分比，輸出變暗背景搭配紅色差異標示與黃色外框的 diff.png。',
            highlights: [
              'Baseline Key 採 URL + Viewport + Full-page 的 SHA-256 前 20 碼，各環境互不干擾',
              '使用 PIL.ImageChops.difference 搭配 pixel_threshold（預設 20）與 diff_threshold_percent（0.5%）',
              '同一 Baseline Key 加裝 async lock，防止併發初次執行時重複建圖衝突'
            ],
            sampleJson: `{
  "url": "https://example.com",
  "viewport_width": 1280,
  "viewport_height": 720,
  "diff_threshold_percent": 0.5,
  "pixel_threshold": 20,
  "fail_on_size_change": true
}`
          }
        ]
      },
      architectureSection: {
        title: '統一回應契約、歷史紀錄 API 與資料模型',
        description: '所有測試模組皆回傳統一 JSON 結構並自動持久化至 SQLite test_history 資料表，提供統計與稽核查詢。',
        kind: 'table',
        columns: ['端點 / 元件', '格式 / 用途', '詳細規格'],
        rows: [
          ['POST /api/tests/*', '統一測試回傳格式', '包含 passed、summary、history_id、recorded_status、duration_ms、test_type、target'],
          ['GET /api/history', '分頁篩選查詢', '支援 ?limit=30&offset=0&test_type=e2e 篩選歷史執行紀錄'],
          ['GET / DELETE /api/history/{id}', '單筆詳情與清理', '檢視完整 JSON details 與截圖路徑，或刪除指定執行紀錄'],
          ['GET /api/stats', '全平台統計摘要', '彙總總執行次數、整體通過率、平均耗時與六大模組個別統計'],
          ['test_history Schema', 'SQLite 持久化資料表', '欄位：id, test_type, target, status, summary, score, duration_ms, details (JSON), created_at'],
          ['Artifacts 儲存', 'named volume / backend/data', '統一歸檔 artifacts/e2e/*.png 與 artifacts/visual/<key>/{baseline,current,diff}.png']
        ]
      },
      highlights: [
        {
          title: '企業級容器沙箱防逃逸設計',
          detail: '單元測試採無網路、cap_drop=ALL、nobody 權限與 tarball 注入，且若映像不存在時後端可自動觸發建置 testpulse-pytest:latest。'
        },
        {
          title: 'Docker 內網跨主機測試支援',
          detail: 'docker-compose.yml 內建 host-gateway 對應，容器內可直接透過 http://host.docker.internal:<port> 測試宿主機開發中服務。'
        },
        {
          title: '非同步鎖與尺寸變更警示',
          detail: '視覺回歸對同一 Baseline Key 加裝 async lock 防競態；若頁面尺寸變動則自動於 diff.png 頂部壓上紅色 banner 並依設定判定失敗。'
        }
      ],
      quickStart: {
        note: '推薦使用 Docker Compose 一鍵啟動（內含 Chromium、Noto CJK 字型與 pytest 沙箱），開啟 http://localhost:8000 與 Swagger http://localhost:8000/docs。',
        blocks: [
          {
            label: '方式一：Docker Compose 完整啟動（推薦）',
            lang: 'bash',
            code: `cd HW6
docker compose up --build`
          },
          {
            label: '方式二：本機開發環境啟動（Python 3.11 + Playwright + Docker）',
            lang: 'bash',
            code: `cd HW6
pip install -r backend/requirements.txt
python -m playwright install chromium
docker build -t testpulse-pytest:latest backend/sandbox
python -m uvicorn backend.main:app --reload --host 0.0.0.0 --port 8000`
          }
        ]
      }
    },

    // =========================================================================
    // HW7
    // =========================================================================
    {
      id: 'hw7',
      code: 'HW7',
      cardIndex: '07',
      group: 'homework',
      shortName: '金門 3D 暗空地圖',
      shortTitle: '金門 3D 暗空與光影地圖',
      stageTag: '3D 與邊緣',
      slideBullets: [
        '單一 index.html 零後端架構，Three.js 呈現 WGS84 五鄉鎮地形',
        '支援點擊地形新增足跡、自動解析照片 EXIF 與 0–100 觀星評分',
        '透過 Cloudflare Workers Static Assets 全球邊緣部署自動 HTTPS'
      ],
      speakerCue: '「HW7 我做了一個零後端的金門 3D 暗空觀星地圖，單一 HTML 檔用 Three.js 畫出金門五鄉鎮地形，點地圖可以上傳照片自動讀 EXIF 記錄光影足跡。這週也搭配課程用 Cloudflare Workers 做了全球邊緣部署，零伺服器成本又能自動上 HTTPS。」',
      coverSrc: 'assets/hw7-01.png',
      categoryTag: '3D / Edge',
      fullTitle: 'HW7 — 金門 3D 暗空與光影足跡地圖（WebGL + Cloudflare Workers）',
      oneLiner: '零建置單一 index.html 實作的金門五鄉鎮 3D WebGL 暗空觀測地圖，支援 EXIF 解析、觀星評分與 Cloudflare 全球邊緣部署。',
      techTags: ['Three.js r160', 'OrbitControls', 'GSAP 3.12', 'exif-js 2.3', 'LocalStorage', 'Cloudflare Workers Static Assets', 'Wrangler'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW7',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW7/README.md',
      liveUrl: 'https://frosty-king-4c81.s111410543.workers.dev/',
      deployUrl: 'https://frosty-king-4c81.s111410543.workers.dev/',
      links: [
        { label: 'Cloudflare 線上展示 ↗', url: 'https://frosty-king-4c81.s111410543.workers.dev/', kind: 'cloudflare' }
      ],
      cloudflareGuide: {
        kicker: 'CLOUDFLARE STATIC ASSETS & EDGE ARCHITECTURE',
        title: 'Cloudflare 架設流程與邊緣節點原理',
        subtitle: '整理本週課程實作流程：如何將零後端靜態前端以 Wrangler CLI 推上 Cloudflare Workers Static Assets，並透過全球邊緣網路提供低延遲、自動 HTTPS 的網頁服務。',
        deploySteps: [
          {
            step: '01',
            title: '準備靜態前端與 wrangler.toml 設定',
            detail: '整理單一 index.html 靜態頁面，於專案根目錄建立 wrangler.toml，指定專案名稱（name = "frosty-king-4c81"）、相容日期（compatibility_date）與 [assets] directory = "."（binding = "ASSETS"）。'
          },
          {
            step: '02',
            title: 'Wrangler CLI 登入與權限驗證',
            detail: '透過 npx wrangler login 開啟瀏覽器完成 Cloudflare 帳號 OAuth 授權登入，並可執行 npx wrangler whoami 確認本機憑證與目標部署帳號無誤。'
          },
          {
            step: '03',
            title: '單指令部署至 Workers Static Assets',
            detail: '執行 npx wrangler deploy，Wrangler 會自動掃描並上傳靜態資源至 Cloudflare Workers Static Assets，數秒內即完成發布並取得可公開訪問的 workers.dev 網址。'
          }
        ],
        edgeConcepts: [
          {
            label: 'EDGE POP 就近快取',
            title: '使用者請求由最近邊緣節點直接回應',
            detail: '當瀏覽器連線至站點時，Anycast 網路會將請求導向距離使用者最近的 Cloudflare Edge PoP 邊緣節點，直接從快取回傳靜態檔案，避免長距離跨區傳輸造成的高延遲。'
          },
          {
            label: 'AUTO HTTPS / TLS',
            title: '邊緣自動簽發憑證與全程加密',
            detail: 'Cloudflare 內建自動化 SSL/TLS 憑證簽發與續期機制，不需自行申請憑證或設定 Nginx 反向代理，開站即具備完整 HTTPS 安全連線。'
          },
          {
            label: 'ZERO-OPS ARCHITECTURE',
            title: '免維運傳統後端主機與彈性擴展',
            detail: '無須自建或維護傳統 VM、Linux 主機與負載平衡器；純靜態資源搭配瀏覽器端 Three.js 運算，由全球邊緣網路自動吸收併發流量，達到零維運成本的雲端架設。'
          }
        ]
      },
      overviewParagraphs: [
        '金門的觀星秘境與攝影座標往往零散分佈於部落格與社群貼文，難以從地理與光害維度整體規劃拍攝路線。本專案以「單一 index.html、零後端、零 bundler」的極簡架構，運用 Three.js r160 依真實 WGS84 經緯度投影建構金城、金寧、金湖、金沙、烈嶼五鄉鎮 3D 地形與太武山起伏，將暗空景點化為可互動光點，搭配星空、流星、座標 HUD、羅盤與即時經緯度換算。',
        '除內建 5 個搭配程序化 Canvas 攝影示意圖的精選景點（昔果山海灘、太武山、慈湖、建功嶼、模範街）與 0–100 觀星條件評分（Bortle 1–9 光害尺標、雲量、月相）外，使用者還能直接點擊 3D 地形新增個人「光影足跡」，拖曳照片自動讀取相機／鏡頭／光圈／快門／ISO／GPS 等 EXIF 資訊，壓縮為 JPEG 儲存於本機 LocalStorage，並透過 Cloudflare Workers Static Assets 部署至全球邊緣網路自動啟用 HTTPS。'
      ],
      visualType: 'hw7-3d-edge',
      screenshots: [
        {
          src: 'assets/hw7-01.png',
          title: '金門五鄉鎮 3D 暗空地形全景',
          caption: 'Three.js 呈現五鄉鎮地形起伏、暗空光點、星空背景與左側 LIGHT TRACE INDEX 快速飛行導覽清單。'
        },
        {
          src: 'assets/hw7-02.png',
          title: '景點資訊面板（太武山 KM-02）',
          caption: '點擊光點後相機自動飛行對焦，右側展開程序化照片、EXIF 參數、WGS84 座標、現場故事與 0–100 觀星評分。'
        },
        {
          src: 'assets/hw7-03.png',
          title: '新增自訂光影足跡表單',
          caption: '直接點擊 3D 地形放置光點，拖曳照片自動解析 EXIF（缺漏時套用夜拍預設值）並以 JPEG 寫入 LocalStorage。'
        }
      ],
      interactiveConfig: {
        iframeSrc: 'assets/hw7-live.html',
        liveUrl: 'https://frosty-king-4c81.s111410543.workers.dev/',
        wranglerToml: `name = "frosty-king-4c81"
compatibility_date = "2026-12-07"

[assets]
directory = "."
binding = "ASSETS"`,
        edgeFlow: [
          { step: '01', title: '使用者瀏覽器 (HTTPS)', desc: '自動啟用 TLS 憑證，無需自行申請或續簽 SSL' },
          { step: '02', title: 'Cloudflare 全球邊緣節點', desc: '由距離最近的 PoP 節點直接回傳快取中的 HW7/index.html' },
          { step: '03', title: '純前端瀏覽器運算', desc: 'CDN 載入 Three.js / GSAP / exif-js，3D 渲染與 LocalStorage 全在本地完成' }
        ],
        edgeBenefits: [
          '全球邊緣低延遲快取，免自架 VM、容器或反向代理',
          '免費方案即可支撐課程展示與一般流量，零維運成本',
          'wrangler deploy 單指令上線，Dashboard 支援一鍵版本回復',
          '亦支援 Cloudflare Pages 連結 GitHub，每次 Push 自動部署與 PR 預覽'
        ]
      },
      architectureSection: {
        title: '內建五大暗空光影足跡與前端技術棧',
        description: '五個內建景點涵蓋 Bortle 2～6 光害等級，照片由 Canvas 依色溫與主題程序化生成，零外部圖檔授權風險。',
        kind: 'table',
        columns: ['代號', '景點名稱', '所屬鄉鎮', '拍攝主題', 'Bortle 光害等級'],
        rows: [
          ['KM-01', '昔果山海灘', '金寧鄉', '日出／飛機', 'Bortle 3'],
          ['KM-02', '太武山', '金湖鎮', '制高點／星空', 'Bortle 2（最低光害）'],
          ['KM-03', '慈湖', '金寧鄉', '夕陽／星空', 'Bortle 3'],
          ['KM-04', '建功嶼', '金城鎮', '潮汐／藍調', 'Bortle 3'],
          ['KM-05', '模範街', '金城鎮', '街拍／燈火', 'Bortle 6']
        ]
      },
      highlights: [
        {
          title: '雙向 WGS84 經緯度與 3D 平面投影',
          detail: '以金門中心點（24.4575°N, 118.3425°E）換算公尺尺度投影至 Three.js XZ 平面，游標移動與點擊地形時即時反向換算回 WGS84 經緯度。'
        },
        {
          title: '程序化 Canvas 視覺與 EXIF／LocalStorage 雙重防呆',
          detail: '內建景點照片依主題程序化繪製；自訂照片若缺 EXIF 自動退回夜拍預設值；讀取 kinmen_light_traces_v1 時逐筆驗證型別，損壞資料不影響整體地圖運作。'
        },
        {
          title: '渲染效能上限與無障礙可及性',
          detail: '限制 devicePixelRatio 上限為 2、尊重 prefers-reduced-motion 降低動畫量、按需觸發 raycasting，並對面板與按鈕標註 aria-label / aria-live / aria-hidden。'
        }
      ],
      quickStart: {
        note: '可直接訪問線上版，或於本機以靜態伺服器啟動／透過 Wrangler 部署至 Cloudflare Workers。',
        blocks: [
          {
            label: '本機靜態伺服器預覽',
            lang: 'bash',
            code: `cd HW7
python -m http.server 8080
# 開啟 http://localhost:8080`
          },
          {
            label: '使用 Wrangler CLI 部署至 Cloudflare Workers',
            lang: 'bash',
            code: `npm install -g wrangler
wrangler login
cd HW7
wrangler dev      # 本機模擬 Workers 環境
wrangler deploy   # 正式發布至 https://frosty-king-4c81.s111410543.workers.dev/`
          }
        ]
      }
    },

    // =========================================================================
    // HW8
    // =========================================================================
    {
      id: 'hw8',
      code: 'HW8',
      cardIndex: '08',
      group: 'homework',
      shortName: 'pyvision-bot (PyPI)',
      shortTitle: 'pyvision-bot 影像自動化套件',
      stageTag: '開源套件',
      slideBullets: [
        '正式打包發佈至 PyPI（v0.1.0），一行 pip install 即可使用',
        '以 OpenCV 模板比對與 NMS 去重，同步支援 Desktop 與 Android ADB',
        'ADB 截圖零落地記憶體解碼，內建擬人化 jitter 與 DI 可測設計'
      ],
      speakerCue: '「HW8 把我寫的 OpenCV 影像自動化工具正式打包發佈到 PyPI 上，現在任何人只要一行 pip install pyvision-bot 就能裝。它同時支援電腦桌面跟 Android ADB 操作，而且 ADB 截圖全程在記憶體解碼不寫暫存檔，執行效率很高。」',
      categoryTag: 'PyPI',
      fullTitle: 'HW8 — pyvision-bot 跨平台影像自動化開源套件（已發佈至 PyPI）',
      oneLiner: '以 OpenCV 模板比對驅動、同時支援跨平台桌面（Desktop）與 Android（ADB）的 Python 影像自動化函式庫（v0.1.0）。',
      techTags: ['PyPI (v0.1.0)', 'OpenCV (matchTemplate)', 'NMS 去重', 'mss + PyAutoGUI', 'Android ADB', 'Type Hints (py.typed)', 'pytest'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW8/pyvision-bot',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW8/pyvision-bot/README.md',
      liveUrl: 'https://pypi.org/project/pyvision-bot/',
      links: [
        { label: 'PyPI 套件 ↗', url: 'https://pypi.org/project/pyvision-bot/', kind: 'live' }
      ],
      overviewParagraphs: [
        '第 10 週作業的核心目標是完成「從個人腳本到標準化公開軟體套件」的工程躍遷，將自行設計開發的影像自動化函式庫 pyvision-bot 依 PEP 規範完成打包、驗證（twine check）並正式發佈至全球 PyPI 套件庫，支援 Python 3.9+ 與完整靜態型別註記（附 py.typed）。',
        '套件底層以 OpenCV cv2.matchTemplate（TM_CCOEFF_NORMED）進行高效率灰階模板比對，並透過抽象類別 BaseBackend 解耦操作後端：內建 DesktopBackend（mss 截圖 + pyautogui 操作）與 ADBBackend（adb exec-out screencap 記憶體串流解碼不寫暫存檔 + adb shell input），提供 ROI 區域找圖自動換算全螢幕絕對座標、find_all 非極大值抑制（NMS）多目標去重、wait_and_click 輪詢等待，以及含隨機微延遲與座標 jitter 偏移的擬人化操作。'
      ],
      visualType: 'hw8-pypi',
      terminalDemo: {
        pipInstallCmd: 'pip install pyvision-bot',
        pypiUrl: 'https://pypi.org/project/pyvision-bot/',
        version: '0.1.0',
        filename: 'python — pyvision-bot API & CLI Demo',
        badge: 'PyPI Published · MIT License',
        tabs: [
          {
            label: 'Desktop 桌面自動化',
            lang: 'python',
            code: `from pyvision_bot import ROI, VisionBot

bot = VisionBot(mode="desktop")

# 等待登入按鈕出現（最多 15 秒），找到後點擊中心並加入 ±3 px 擬人化偏移
clicked = bot.wait_and_click("assets/login_button.png", timeout=15, jitter=3)
print("clicked:", clicked)

# 僅在左上角 ROI 區域搜尋，回傳仍自動換算為全螢幕絕對座標
match = bot.find("assets/icon.png", roi=ROI(0, 0, 1280, 720))
if match:
    print("center:", match.center, "confidence:", match.confidence)`
          },
          {
            label: 'Android (ADB) 模式',
            lang: 'python',
            code: `from pyvision_bot import VisionBot

# 支援指定裝置序號，或不填時自動連線唯一 ADB 裝置
bot = VisionBot(mode="adb", device_serial="emulator-5554")

# 等待開始按鈕並點擊（ADB 截圖直接於記憶體 cv2.imdecode 解碼，不寫暫存檔）
bot.wait_and_click("assets/start.png", timeout=20, jitter=2)

# 由下往上滑動，附帶 20–80ms 隨機前導延遲與 ±5px 偏移
bot.swipe(540, 1600, 540, 400, duration=0.4, jitter=5)
print("screen shape:", bot.screenshot().shape)`
          },
          {
            label: 'demo.py matcher 實測輸出',
            lang: 'bash',
            code: `$ cd HW8/pyvision-bot
$ python examples/demo.py matcher

螢幕尺寸: (240, 320, 3)
匹配框: (150, 80, 60, 40)
中心點: (180, 100)
信心: 1.0

# 執行完整單元測試（使用合成 numpy 影像 + Mock Backend，免真實螢幕/手機）
$ pytest`
          }
        ],
        note: 'pyvision-bot 為純 Python 函式庫，無內建 GUI；可透過 examples/demo.py 的 matcher / screen / find / click / adb 子指令直接驗證。'
      },
      architectureSection: {
        title: '公開 API 規格與可擴充依賴注入架構',
        description: 'VisionBot 支援 backend、matcher 與 rng（固定種子 Random）注入，便於單元測試與接入模擬器／遠端桌面等自訂後端。',
        kind: 'table',
        columns: ['類別 / 方法', '參數與回傳型別', '功能說明'],
        rows: [
          ['VisionBot.screenshot()', '-> np.ndarray', '透過當前 Backend 擷取 BGR 畫面陣列（ADB 模式全程記憶體解碼）'],
          ['VisionBot.find()', '(template_path, threshold=None, roi=None) -> MatchResult | None', '尋找最佳匹配目標；ROI 搜尋結果自動轉為全螢幕絕對座標'],
          ['VisionBot.find_all()', '(template_path, threshold=None, roi=None, max_results=None) -> list[MatchResult]', '以 NMS（預設 nms_iou=0.3）濾除重疊框，回傳所有獨立目標'],
          ['VisionBot.click() / swipe()', '(x, y, jitter=0) / (x1, y1, x2, y2, duration=0.3, jitter=0)', '動作前插入 20–80 ms 隨機延遲與 ±jitter 像素偏移'],
          ['VisionBot.wait_for() / wait_and_click()', '(template_path, timeout=10.0, interval=0.5, ...)', '自動輪詢直到目標出現或逾時，支援找到後立即點擊中心'],
          ['TemplateMatcher / MatchResult / ROI', 'threshold=0.85, grayscale=True, nms_iou=0.3', '支援檔案路徑、Path 或 numpy 陣列模板；ROI 越界自動裁切、完全出界拋 ValueError'],
          ['BaseBackend (抽象基底類別)', 'screenshot() / click() / swipe()', '繼承即可自訂模擬器或遠端桌面後端並透過 VisionBot(backend=...) 注入']
        ]
      },
      highlights: [
        {
          title: 'ADB 記憶體串流截圖零落地',
          detail: 'ADBBackend 透過 adb exec-out screencap 直接於記憶體以 cv2.imdecode 解碼為 OpenCV BGR 陣列，大幅減少磁碟 I/O 與暫存檔殘留。'
        },
        {
          title: '可重現測試與依賴注入（DI）設計',
          detail: 'VisionBot 開放注入自訂 backend、matcher 與固定種子 rng；pytest 全數以合成 numpy 影像與 Mock Backend 驗證，不依賴真實螢幕或實體手機。'
        },
        {
          title: '完整打包發佈與操作安全防呆',
          detail: '遵循 python -m build → twine check → twine upload 標準發佈至 PyPI；examples/demo.py click 預設僅預演（dry-run），須顯式加上 --yes 才真的點擊，並保留 PyAutoGUI 左上角 (0, 0) failsafe。'
        }
      ],
      quickStart: {
        note: '可透過 PyPI 一鍵安裝，或從原始碼以開發模式安裝執行合成圖測試。',
        blocks: [
          {
            label: '從 PyPI 安裝套件',
            lang: 'bash',
            code: `pip install pyvision-bot`
          },
          {
            label: '開發安裝、執行安全示範與 pytest 測試',
            lang: 'bash',
            code: `cd HW8/pyvision-bot
python -m pip install -e ".[dev]"
python examples/demo.py matcher
pytest`
          }
        ]
      }
    },

    // =========================================================================
    // HW9
    // =========================================================================
    {
      id: 'hw9',
      code: 'HW9',
      cardIndex: '09',
      group: 'homework',
      shortName: '純手刻極簡 AI Agent',
      shortTitle: '零框架純手刻極簡 AI Agent',
      stageTag: '手刻 Agent',
      slideBullets: [
        '拆掉高階框架黑箱，只用 openai SDK 分五階段從零建構 Agent',
        '逐步疊加 Memory 視窗、RAG 檢索、Tool Calling 與自癒 Harness',
        '單一 .env 通吃 OpenAI / Gemini / Ollama，附 8 章一對一教材'
      ],
      speakerCue: '「HW9 為了真正搞懂 AI Agent 底層，我刻意不用 LangChain 這類框架，只用最基礎的 openai SDK 分五個步驟從零手刻——從最原始的 API 呼叫，一步步加上滑動視窗記憶、RAG 檢索、Tool Calling，最後組成會自己從錯誤中修正的 Agent Loop，並寫成 8 章教學文件。」',
      categoryTag: 'Agent',
      fullTitle: 'HW9 — 從 LLM API 到 Agent：零框架純 Python 手刻極簡 Agent 教材專題',
      oneLiner: '拆掉 LangChain／AutoGen 黑箱，只用 Python 標準函式庫 + openai SDK + python-dotenv，分五階段從零建構 Memory、RAG、Tool Calling 與 Agent Loop。',
      techTags: ['Python 3.10+', 'openai SDK', 'python-dotenv', 'Memory 滑動視窗', 'RAG Chunking', 'Tool Calling JSON Schema', 'Agent Harness', 'OpenAI / Gemini / Ollama'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW9/llm-to-agent',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW9/llm-to-agent/README.md',
      links: [],
      overviewParagraphs: [
        '許多開發者透過高階框架快速拼出 AI Agent Demo，但一旦遇到「模型沒產出 tool_calls、記憶被意外截斷、工具參數型別錯誤或迴圈失控」時往往無從除錯。本專題反其道而行，刻意不使用 LangChain、LlamaIndex、CrewAI 或 AutoGen，僅依賴 openai 官方 SDK 與 python-dotenv，以「每一階段只新增一層能力」的方式，搭配 8 章系統化白話技術文件，完整揭露 Agent 底層運作原理。',
        '系統總架構凝練為一句核心準則：「LLM 負責決定，Harness 負責控制，Tool 負責行動，Memory 負責記得，RAG 負責查資料。」所有 5 支範例程式均共用同一組 .env 設定（OPENAI_BASE_URL / OPENAI_API_KEY / OPENAI_MODEL），可無縫切換 OpenAI、Google Gemini OpenAI 相容端點（/v1beta/openai/）或本地 Ollama（如 qwen2.5:7b），並將步數上限、token 預算、錯誤自癒與可觀測性完全攤在陽光下。'
      ],
      visualType: 'hw9-agent-steps',
      interactiveConfig: {
        coreMotto: 'LLM 負責決定，Harness 負責控制，Tool 負責行動，Memory 負責記得，RAG 負責查資料。',
        steps: [
          {
            step: 'Step 1',
            title: '最原始的 LLM API 呼叫',
            file: 'examples/step1_raw_api.py',
            capability: '單次 Chat Completions Request / Response',
            problemSolved: '透過三組對照實驗證明「模型本身無狀態，記憶是呼叫端重送歷史」。',
            cmd: 'python examples/step1_raw_api.py',
            output: `實驗 A（告知名字）    -> 模型回覆：「收到，小明。」
實驗 B（獨立新呼叫）  -> 模型不知道使用者名字（驗證 Stateless 本質）
實驗 C（手動塞入歷史）-> 模型正確回答出「小明」`
          },
          {
            step: 'Step 2',
            title: '多輪記憶與滑動視窗',
            file: 'examples/step2_memory.py',
            capability: 'messages 歷史陣列 + 以「輪」為單位的滑動視窗截斷',
            problemSolved: '解決多輪對話失憶問題，同時控制 context 長度不爆掉。',
            cmd: 'python examples/step2_memory.py --max-turns 1',
            output: `[History] 隨對話輪次自動累積 user / assistant 訊息
[--max-turns 1 觀察] 較早的自我介紹被滑動視窗截斷
[System 提示] payload 自動插入「較早的對話已被截斷」標記，模型誠實回覆不知道`
          },
          {
            step: 'Step 3',
            title: 'RAG 檢索增強生成',
            file: 'examples/step3_rag.py',
            capability: '文本切塊（Chunking）、關鍵詞檢索、組裝帶引用編號的 Prompt',
            problemSolved: '讓模型依據私有知識庫（data/knowledge.txt）回答並附引用，無命中時誠實拒答。',
            cmd: 'python examples/step3_rag.py --dry-run',
            output: `[Chunking] data/knowledge.txt 切分為 14 個 chunk
[Query: max_steps] 命中第 6 節 -> 回答附帶引用標記 [1]、[2]
[Query: 今天天氣]  0 命中 -> 模型回答「知識庫沒有提到」，抑制幻覺`
          },
          {
            step: 'Step 4',
            title: 'Tool Calling 工具呼叫',
            file: 'examples/step4_tool_calling.py',
            capability: 'JSON Schema 宣告 + 外層 Python 工具執行器 + role=tool 回傳',
            problemSolved: '證明 LLM 只產出結構化 JSON 意圖，真正執行動作並回傳結果／錯誤的是外層程式。',
            cmd: 'python examples/step4_tool_calling.py',
            output: `[LLM 回傳的 tool_calls] {"name": "calculate", "arguments": "{\\"expr\\": \\"1/0\\"}"}
[Harness / Tool Call]   執行 Python calculate 函式
[Tool Result]           ERROR: ZeroDivisionError -> 送回模型後由 LLM 向使用者解釋不能除以零`
          },
          {
            step: 'Step 5',
            title: '完整 Mini Agent 與錯誤自癒迴圈',
            file: 'examples/step5_mini_agent.py',
            capability: 'Memory + RAG + 多工具 + Harness 控制外殼 + 防呆上限',
            problemSolved: '在 max_steps 與 token 預算保護下，具備連續決策與從工具錯誤中自動修正的能力。',
            cmd: 'python examples/step5_mini_agent.py',
            output: `[Step 1/8] LLM 呼叫 read_text_file({"path": "data/pricing.txt"})
  [Tool Result/失敗] ERROR: FileNotFoundError...
[Step 2/8] Agent 改查知識庫 -> 呼叫 search_knowledge
  [Tool Result/成功] ... max_steps 建議值為 8 ...
[Step 3/8] LLM 呼叫 calculate -> 40
[Step 4/8] 不再呼叫工具
[Final Answer] ... max_steps=8，最多約 40 秒 ...`
          }
        ],
        chapters: [
          { ch: '第 1 章', title: '全景地圖與核心名詞白話對照', file: 'docs/01-overview-and-glossary.md', codeRef: '全景概念' },
          { ch: '第 2 章', title: '起點——拆解最原始的 LLM API', file: 'docs/02-raw-llm-api.md', codeRef: 'step1_raw_api.py' },
          { ch: '第 3 章', title: 'Memory 記憶系統怎麼做出來的', file: 'docs/03-memory.md', codeRef: 'step2_memory.py' },
          { ch: '第 4 章', title: 'RAG 檢索增強生成', file: 'docs/04-rag.md', codeRef: 'step3_rag.py' },
          { ch: '第 5 章', title: 'Tool Calling 工具呼叫與 MCP', file: 'docs/05-tool-calling.md', codeRef: 'step4_tool_calling.py' },
          { ch: '第 6 章', title: 'Shell / Harness 與回饋迴圈', file: 'docs/06-harness-and-agent-loop.md', codeRef: 'step5_mini_agent.py' },
          { ch: '第 7 章', title: '真實 Agent 的工程挑戰與防呆設計', file: 'docs/07-engineering-and-safety.md', codeRef: 'step5_mini_agent.py' },
          { ch: '第 8 章', title: 'AI 自學歷程與五題靈魂拷問檢核', file: 'docs/08-self-learning-log.md', codeRef: '全單元總檢核' }
        ]
      },
      architectureSection: {
        title: '單一職責模組劃分與三端點相容設計',
        description: '每支範例檔皆可獨立執行，無需前置跑完其他步驟；更換模型供應商僅需修改 .env 三個環境變數。',
        kind: 'table',
        columns: ['檔案 / 端點類型', '核心職責 / 端點位址', '設計邊界與注意事項'],
        rows: [
          ['examples/common.py', '讀取 .env、建立 client、終端排版、token 估算、訊息截斷', '不含任何 Agent 業務邏輯；偵測 localhost 自動補齊 key="ollama" 並將 stdout 切 UTF-8'],
          ['OpenAI 官方端點', 'https://api.openai.com/v1（如 gpt-4o-mini）', '標準 Chat Completions 與原生 tools 呼叫'],
          ['Google Gemini 相容端點', 'https://generativelanguage.googleapis.com/v1beta/openai/', '注意路徑結尾須為 /v1beta/openai/（如 gemini-2.5-flash）'],
          ['本地 Ollama 推論', 'http://localhost:11434/v1（如 qwen2.5:7b）', 'Step 4 / Step 5 需選用支援 tool calling 之本地模型']
        ]
      },
      highlights: [
        {
          title: '錯誤可視化與自癒迴圈（Self-Healing Loop）',
          detail: '缺少 .env 或遭遇 401/404 連線異常皆給出明確中文排查指引；工具執行失敗（如 FileNotFoundError / ZeroDivisionError）不中斷程式，而是轉成錯誤字串回饋給 LLM 促其修正下一步策略。'
        },
        {
          title: '雙重防呆上限（max_steps 與 token_budget）',
          detail: '防止 Agent 陷入無限工具呼叫迴圈或耗盡額度，觸發上限時誠實回報「任務未完成」，並支援 --max-steps 2 與 --debug 模式即時觀察 payload。'
        },
        {
          title: '文件與可執行程式碼 1 對 1 驗證',
          detail: '第 2～6 章教材程式碼片段均直接節錄自 step1～step5 真實檔案，並於第 8 章附上五題核心觀念靈魂拷問（如 arguments 型別、滑動視窗為何按輪截斷）。'
        }
      ],
      quickStart: {
        note: '先建立虛擬環境、安裝 requirements.txt（僅 openai 與 python-dotenv）並設定 .env；Step 3 支援免 API 金鑰 --dry-run。',
        blocks: [
          {
            label: '環境建置與免金鑰 RAG 乾跑測試',
            lang: 'powershell',
            code: `cd HW9/llm-to-agent
python -m venv .venv
.\\.venv\\Scripts\\Activate.ps1
python -m pip install -r requirements.txt
Copy-Item .env.example .env
python examples/step3_rag.py --dry-run`
          },
          {
            label: '執行完整 Step 5 Mini Agent（支援互動與防呆觀察）',
            lang: 'bash',
            code: `python examples/step5_mini_agent.py
python examples/step5_mini_agent.py --max-steps 2 --debug
python examples/step5_mini_agent.py --interactive`
          }
        ]
      }
    },

    // =========================================================================
    // HW10
    // =========================================================================
    {
      id: 'hw10',
      code: 'HW10',
      cardIndex: '10',
      group: 'homework',
      shortName: 'Lean 4 形式化數學庫',
      shortTitle: 'mini-lean-lib 形式化數學驗證',
      stageTag: '形式驗證',
      slideBullets: [
        '零 Mathlib 依賴、僅守 4 條透明公理，由 CI 全庫稽核零 sorryAx',
        '涵蓋數論、一般行列式、微積分、測度論、CLT 與複變分析',
        '引入 Grind 橋接重構使建置提速 58%（19.9s → 8.4s）並設行數紅線'
      ],
      speakerCue: '「HW10 挑戰用 Lean 4 做形式化數學證明，而且不依賴龐大的 Mathlib，只用 4 條透明公理從頭建構。除了證明數論、微積分跟中央極限定理之外，我還在 CI 裡加了自動公理稽核跟檔案行數預算檢查，確保零 sorry、程式碼也保持好讀。」',
      categoryTag: 'Lean 4',
      fullTitle: 'HW10 — mini-lean-lib（Lean 4 零 Mathlib 形式化數學驗證框架）',
      oneLiner: '不依賴 Mathlib、僅用 Lean 4 Core 與 4 條透明公理打造的完整數學定理庫，搭配 CI 自動公理稽核與 grind Tactic 工程化重構。',
      techTags: ['Lean 4', '零 Mathlib 依賴', '4 條透明公理', 'AxiomAudit CI', 'Minilib.Grind', 'budget.sh', '形式化驗證'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/HW10',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/HW10/README_Week13.md',
      links: [
        { label: 'lean-minilib GitHub ↗', url: 'https://github.com/ccc-lean/lean-minilib/', kind: 'github' },
        { label: 'GitHub Pages 參考書 ↗', url: 'https://ccc-lean.github.io/lean-minilib-books/book/html/Logic.html', kind: 'pages' }
      ],
      overviewParagraphs: [
        '本週專題深入探索「形式化驗證（Formal Verification）」如何透過定理證明器 Lean 4 確保數學與軟體邏輯達到 100% 機器可驗證的正確性。mini-lean-lib（「small mathlib」）刻意不依賴龐大的 Mathlib，僅建構於 Lean 4 Core 之上，以嚴格分層、單向依賴（上層只依賴下層、零循環）的架構，從命題邏輯與集合論一路推進至數論、群環域、一般 n×n 行列式與 Cayley–Hamilton、實分析與 Riemann／Lebesgue 積分、測度論與中央極限定理（CLT）、Banach／Hilbert 泛函分析，以及複變 Goursat／Cauchy 積分公式與代數基本定理（FTA）。',
        '在軟體工程治理面向，專案於 roadmap.md 中完整展現了極具典範意義的演化紀律：從 v0.25 建立 scripts/AxiomAudit.lean 自動對每一條定理、定義與實例執行公理稽核（絕不容許 sorryAx 或白名單外公理），到 v0.26 拆解過胖的 Calculus.lean、v1.1–v1.7 引入 Minilib.Grind 橋接 Lean Core 的 grind tactic 使乾淨重建時間由 19.9 秒驟降至 8.4 秒（-58%），再透過 budget.sh 強制控管「單檔 ≤ 1,000 行、單一證明 ≤ 120 行」的可讀性紀律。'
      ],
      visualType: 'hw10-lean4',
      terminalDemo: {
        filename: 'lean4 — Minilib 公理稽核、建置與品質預算檢查',
        badge: 'Lean 4 Core · Zero sorryAx',
        tabs: [
          {
            label: 'Lean 4 匯入與公理透明查驗',
            lang: 'lean',
            code: `import Minilib

-- 檢驗任一定理實際依賴的公理清單（核心承諾：僅 4 條透明公理，零 sorry）
#print axioms Minilib.ProbSpace.p_compl

-- CI 公理稽核白名單（scripts/AxiomAudit.lean）：
--   Lean 標準內建：propext, Quot.sound, Classical.choice
--   Minilib 四條公理：
--     1. Minilib.em                      (排中律)
--     2. Minilib.Real                    (實數型別)
--     3. Minilib.instLinearOrderedFieldReal (有序域結構)
--     4. Minilib.completeness            (Dedekind 完備性)`
          },
          {
            label: 'CI 驗證流程（lake / AxiomAudit / budget）',
            lang: 'bash',
            code: `# 1. 編譯完整函式庫與 Examples/ 迴歸測試（編譯通過即所有範例成立）
$ lake build

# 2. 對所有定理、定義與實例執行自動公理稽核（出現 sorryAx 或未列白名單公理即失敗）
$ lake env lean scripts/AxiomAudit.lean

# 3. 檢查模組可讀性規則（單檔 <= 1,000 行、單一證明 <= 120 行）與產物大小
$ ./scripts/budget.sh

# 4. 檢查自動產生的 doc/theorems.md 是否與原始碼同步
$ python scripts/gen_theorems.py --check`
          }
        ],
        note: '亦可免安裝環境，直接將單一 Minilib/*.lean 貼至 https://live.lean-lang.org/ 透過 Infoview 逐步檢視證明目標。'
      },
      interactiveConfig: {
        engineeringMetrics: [
          { label: '核心公理承諾', value: '4 條公理', sub: 'em / Real / 有序域 / Dedekind 完備性，零 sorryAx' },
          { label: 'v1.1–v1.7 Grind 重構', value: '19.9s → 8.4s', sub: '8 核乾淨重建提速 58%，長證明大幅精簡（IVT 112→38 行）' },
          { label: '模組可讀性紅線', value: '≤ 1,000 / ≤ 120 行', sub: '單檔上限 1,000 行、單一證明上限 120 行（budget.sh 守門）' },
          { label: 'v1.0 基準規模', value: '37+ 模組 / ~1,200 宣告', sub: '後續持續擴充至測度論、CLT、泛函分析與複變分析' }
        ],
        domains: [
          {
            name: '數論與組合',
            theorems: ['算術基本定理（質因數分解存在唯一）', 'Bézout 恆等式與中國剩餘定理 (CRT)', '費馬小定理、Euler 定理與 Wilson 定理雙向充要', 'Fermat 二平方和定理與 4k+1 / 4k+3 質數無限多', 'Fibonacci Cassini / Binet / gcd(Fₘ, Fₙ) 與 Catalan 整數性']
          },
          {
            name: '代數與線性代數',
            theorems: ['有限群 Lagrange 定理、a^|G| = 1 與質數階循環群', '環同態核是理想、域只有平凡理想', '一般 n×n 行列式交錯性、乘法性 det(AB)=det A·det B 與轉置不變', '伴隨矩陣 A·adj A = det A·I、Cramer 法則與一般 Cayley–Hamilton 定理', '代數基本定理 (FTA) 與複方陣必有特徵值']
          },
          {
            name: '實分析、級數與微積分',
            theorems: ['IVT / EVT / Rolle / MVT / L\'Hôpital / n 階 Taylor 與反函數定理', 'exp / log / sin / cos 級數建構、ODE 解唯一與 Euler 恆等式 e^(iπ)+1=0', 'Riemann 積分、微積分基本定理 (FTC)、變數變換、Fubini 與矩形 Green 定理', 'Basel 問題 Σ1/n² = π²/6、Wallis 乘積、Stirling 公式與 e 是無理數', 'Weierstrass 多項式逼近定理、算幾 / Jensen / Young / Hölder 不等式']
          },
          {
            name: '測度、機率、拓撲與泛函',
            theorems: ['Carathéodory 外測度定理與 [0,1] Lebesgue 測度建構', 'Lebesgue 單調收斂定理 (MCT)、控制收斂定理 (DCT) 與 Riemann 積分一致', 'Borel–Cantelli 引理、強大數法則 (Strong LLN) 與中央極限定理 (CLT)', '一般拓撲緊緻／連通、Urysohn 引理、Baire 範疇、一致有界與開映射定理', 'Hilbert 空間 Riesz 表示定理、Parseval 恆等式與複變 Goursat / Liouville 定理']
          }
        ]
      },
      architectureSection: {
        title: '軟體工程治理演化里程碑（萃取自 roadmap.md）',
        description: 'mini-lean-lib 不只是數學證明集合，更實踐了 CI 自動化守門、模組解耦重構與效能基準管控等現代軟體工程原則。',
        kind: 'table',
        columns: ['演化階段', '工程問題與改進措施', '量化驗證成果'],
        rows: [
          ['階段 A（v0.25）信任與文件', '以 scripts/AxiomAudit.lean 取代人工檢查公理；CI 改為 lake build 全建置並清除過時文件', 'CI 永遠自動攔截 sorryAx 與未授權公理，文件過時句數歸零'],
          ['階段 B（v0.26）拆解巨型檔', '將 2,317 行的 Calculus.lean 拆為 Order / Real / Limits / RealAnalysis，保留 Calculus.lean 為彙總入口', '拆分前後 464 條定理公理依賴逐條不變，精確標示哪些定理需完備性'],
          ['階段 C（v0.27）證明壓縮', '抽出 bound_extend 有界延拓引理，改寫超標長證明（EVT 182 行、continuousOn_bddAbove 132 行）', 'RealAnalysis 由 631 行降至 397 行（-37%），全庫單證明 ≤ 120 行'],
          ['v1.1–v1.7 Grind Tactic 橋接', '建立 Minilib.Grind 將 CommRing / LinearOrderedField 橋接至 core grind，淘汰耗時 ring_ac', '8 核乾淨重建從 19.9 秒降至 8.4 秒（-58%），Matrix 模組 8.9s → 1.2s'],
          ['v1.8–v1.80+ 系統化數學擴充', '採「簡單 × 重要 × 跨層接軌」原則迭代，依序串聯 FTA、Stirling、Lebesgue、CLT、Hilbert 與 Goursat', '維持零 Mathlib 與 4 條透明公理不變，並由 gen_theorems.py 自動同步目錄']
        ]
      },
      highlights: [
        {
          title: '機器強制把關的「公理透明」承諾',
          detail: '每條定理、定義與實例皆於 CI 中執行 AxiomAudit.lean，任何偷渡 sorry 或超出 4 條白名單公理的提交都會立即觸發紅燈失敗。'
        },
        {
          title: '以架構治理而非口頭自律控管規模',
          detail: '透過 budget.sh 量化監督「單檔 ≤ 1,000 行、單證明 ≤ 120 行」，確保即使擴充超過百個模組，任何讀者仍可快速讀懂單一檔案。'
        },
        {
          title: '向後相容的模組拆分策略',
          detail: '拆分 Calculus.lean 與 ProbStat.lean 時保留原檔作為匯入彙總檔（re-export），在改善內部耦合度的同時達成零破壞性升級。'
        }
      ],
      quickStart: {
        note: '需安裝 Lean 4（版本依 lean-toolchain），或於瀏覽器使用 live.lean-lang.org 試閱單檔。',
        blocks: [
          {
            label: '建置函式庫、執行公理稽核與可讀性預算檢查',
            lang: 'bash',
            code: `lake build
lake env lean scripts/AxiomAudit.lean
./scripts/budget.sh`
          }
        ]
      }
    },

    // =========================================================================
    // DeepShield (期中整合專題)
    // =========================================================================
    {
      id: 'deepshield',
      code: 'MIDTERM',
      cardIndex: 'MIDTERM',
      group: 'midterm',
      shortName: 'DeepShield AI 防禦',
      shortTitle: 'DeepShield — AI 語音與深偽雙層防禦系統',
      stageTag: 'AI 深偽防禦',
      slideBullets: [
        'Monorepo 整合模式 A 事後鑑定儀表板與模式 B Chrome MV3 即時盾',
        '融合語音 30%、視覺 30%、語意 25%、唇音 15% 精算信任分數',
        '內建 ffmpeg 缺失優雅降級機制，並預留深度模型熱插拔接口'
      ],
      speakerCue: '「最後是期中專題 DeepShield，針對現在越來越多的 AI 換臉跟語音詐騙，我做了一套雙層防禦系統：模式 A 是網頁版事後鑑定儀表板，模式 B 是 Chrome 擴充功能，看影片時每 2 秒即時透過 WebSocket 掃描，綜合語音、視覺、唇音跟語意四個維度算出信任分數。」',
      categoryTag: '期中專題',
      fullTitle: 'DeepShield — AI 語音與深偽影片雙層防禦系統',
      oneLiner: '結合「模式 A 事後深度鑑識 Web 儀表板」與「模式 B Chrome MV3 即時串流防護盾」的四維度多模態深偽反詐平台。',
      techTags: ['FastAPI', 'WebSocket', 'React + Vite + TS', 'Chrome Extension MV3', '四維度多模態鑑識', 'imageio-ffmpeg', 'Monorepo'],
      githubDirUrl: 'https://github.com/Chifeng-chiu/_se/tree/main/DeepShield',
      githubReadmeUrl: 'https://github.com/Chifeng-chiu/_se/blob/main/DeepShield/README.md',
      links: [],
      overviewParagraphs: [
        '面對生成式 AI 語音複製與即時換臉深偽詐騙日益氾濫的威脅，期中整合專題 DeepShield 設計出一套「事前即時預警＋事後深度鑑識」的雙層防禦 Monorepo 系統。系統共用同一座 FastAPI 多模態鑑識引擎（backend/），分別驅動以 React + Vite + TypeScript + Tailwind 建構的「模式 A：事後鑑定所 Web Dashboard」，以及能常駐瀏覽器視訊與影音頁面的「模式 B：Chrome Extension MV3 即時防護盾」。',
        '後端 services/ 內建四大物理特徵與語意分析模組——語音鑑識（30%）、視覺深偽（30%）、唇音同步（15%）與防詐語意（25%）——由 orchestrator.py 加權融合計算總體偽造機率並轉換為直覺信任分數（trust_score = 100 - fake_probability）。架構上不僅內建免模型即可運作的啟發式物理特徵 Baseline，更於各分析器預留 *_MODEL_PATH 與 load_deep_model() 接口，隨時可無痛掛載 Xception、EfficientNet、Wav2Vec2 與 Whisper 等預訓練深度學習權重。'
      ],
      visualType: 'deepshield-modes',
      screenshots: [
        {
          src: 'assets/deepshield-01.png',
          title: '01｜DeepShield Web 鑑識儀表板首頁',
          caption: '模式 A 事後深度鑑定所主畫面：提供影音檔案拖放上傳、內建深偽示範案例入口與四維度多模態鑑識總覽。'
        },
        {
          src: 'assets/deepshield-02.png',
          title: '02｜名人深偽示範完整鑑識分析報告',
          caption: '執行內建深偽示範案例後的完整鑑識報告，呈現總體偽造機率、信任分數儀表與語音／視覺／語意／唇音四維度評分。'
        },
        {
          src: 'assets/deepshield-03.png',
          title: '03｜可解釋性證據視覺化（XAI 聲譜／熱圖／話術標記）',
          caption: '呈現音訊頻譜異常、視覺熱力圖與高風險詐騙逐字稿標記，協助使用者直覺掌握判定依據。'
        },
        {
          src: 'assets/deepshield-04.png',
          title: '04｜LINE 反詐警示圖卡彈窗',
          caption: '一鍵產生防詐警示圖卡彈窗，方便將深偽風險摘要即時轉傳親友或通報存證。'
        }
      ],
      interactiveConfig: {
        weights: [
          {
            key: 'audio',
            name: '語音鑑識（Audio Forensics）',
            module: 'services/audio_forensics.py',
            weight: 30,
            color: '#2563EB',
            detail: '分析高頻音訊截斷、聲譜異常與 AI 合成語音物理特徵，預留 Wav2Vec2 掛載接口。'
          },
          {
            key: 'visual',
            name: '視覺深偽（Visual Forensics）',
            module: 'services/visual_forensics.py',
            weight: 30,
            color: '#7C3AED',
            detail: '偵測人臉邊緣偽影、膚質頻域異常與深偽換臉痕跡，預留 Xception / EfficientNet 掛載接口。'
          },
          {
            key: 'semantic',
            name: '防詐語意（Semantic Scam）',
            module: 'services/semantic_scam_analyzer.py',
            weight: 25,
            color: '#DC2626',
            detail: '即時剖析逐字稿中之高風險詐騙話術（如「保證獲利」、「加入老師群組」），預留 Whisper 語音轉寫整合。'
          },
          {
            key: 'avsync',
            name: '唇音同步（AV Sync）',
            module: 'services/av_sync_analyzer.py',
            weight: 15,
            color: '#0D9488',
            detail: '比對影格嘴部運動節奏與音軌能量峰值的一致性，揪出後製配音或對嘴不同步破綻。'
          }
        ],
        modes: {
          modeA: {
            badge: 'MODE A · 事後深度鑑定所',
            title: 'Web Dashboard 完整影音鑑識分析',
            client: 'frontend-web/（React + Vite + TypeScript + Tailwind）',
            endpoint: 'POST /api/v1/analyze/deep',
            protocol: 'HTTP Multipart Upload（支援 .mp4 / .mp3 / .wav）',
            description: '供使用者上傳可疑影片或錄音檔，由 orchestrator.py 並行調度四大分析器進行全段深度掃描，輸出總體偽造機率、四維度子分數、異常時間軸定位與 Base64 視覺化分析圖表。',
            requestSample: `POST /api/v1/analyze/deep
Content-Type: multipart/form-data

file=@suspect_video.mp4   # 支援 .mp4 / .mp3 / .wav`,
            responseSample: `{
  "fake_probability": 72,
  "trust_score": 28,
  "dimensions": {
    "audio_forensics (30%)": 78,
    "visual_forensics (30%)": 65,
    "av_sync_analyzer (15%)": 54,
    "semantic_scam_analyzer (25%)": 86
  },
  "anomaly_timeline": ["00:08-00:14 高頻音訊截斷", "00:12 觸發高風險詐騙詞彙"],
  "charts_base64": ["data:image/png;base64,..."]
}`
          },
          modeB: {
            badge: 'MODE B · 即時串流防護盾',
            title: 'Chrome Extension MV3 每 2 秒即時偵測預警',
            client: 'extension-realtime/（Chrome Manifest V3 擴充套件）',
            endpoint: 'WS /api/v1/ws/realtime-scan',
            protocol: 'WebSocket 雙向低延遲串流（每 2 秒推送一個視窗）',
            description: '於瀏覽器觀看視訊會議、直播或社群短片時常駐保護，每 2 秒擷取音訊片段、畫面影格與即時語音文字送往 realtime_scanner.py，秒級回傳信任分數、燈號狀態（DANGER）與具體警示清單。',
            requestSample: `{
  "audio_b64": "<wav/webm chunk base64>",
  "frames_b64": ["<jpeg base64>"],
  "transcript_snippet": "現在加入老師的群組保證獲利"
}`,
            responseSample: `{
  "timestamp": 12.5,
  "trust_score": 28,
  "status": "DANGER",
  "alerts": [
    "偵測到高頻音訊截斷特徵",
    "觸發高風險詐騙詞彙：保證獲利"
  ],
  "transcript_snippet": "現在加入老師的群組保證獲利..."
}`
          }
        }
      },
      architectureSection: {
        title: 'Monorepo 三模組結構與核心 API 介面',
        description: '以單一倉庫統整後端鑑識核心、事後 Web 儀表板與即時瀏覽器擴充套件，共享模型介面與風險評分公式。',
        kind: 'table',
        columns: ['目錄 / API 端點', '負責角色', '技術與輸出說明'],
        rows: [
          ['backend/main.py & services/*', 'FastAPI 共用鑑識核心', '包含四大分析器、orchestrator.py 總編排與 realtime_scanner.py 即時掃描器'],
          ['frontend-web/', '模式 A：事後鑑定所', 'React + Vite + TypeScript + Tailwind 深度鑑識儀表板'],
          ['extension-realtime/', '模式 B：即時防護盾', 'Chrome Extension Manifest V3，每 2 秒經 WebSocket 回傳即時風險警告'],
          ['GET /api/v1/health', '服務存活探測', '確認後端 API 與鑑識引擎正常啟動（附 Swagger /docs）'],
          ['POST /api/v1/analyze/deep', '模式 A 深度分析端點', '上傳 .mp4/.mp3/.wav，回傳偽造機率、4 維分數、異常時間軸與 Base64 圖表'],
          ['WS /api/v1/ws/realtime-scan', '模式 B 即時 WebSocket', '每 2 秒收送多模態 chunk，回傳 timestamp / trust_score / status / alerts']
        ]
      },
      highlights: [
        {
          title: 'ffmpeg 缺失自動備援與優雅降級（Graceful Degradation）',
          detail: '若主機未安裝系統 ffmpeg，後端自動改用 imageio-ffmpeg 內附二進位檔；即使兩者皆不可用，亦會僅降級音軌分析、讓視覺鑑識繼續正常運作而不崩潰。'
        },
        {
          title: 'Baseline 即開即用＋深度學習模型熱插拔接口',
          detail: '內建啟發式物理特徵演算法確保零權重也能立即展示；各服務模組預留 *_MODEL_PATH 與 load_deep_model() 接口，可平滑升級至 Xception / EfficientNet / Wav2Vec2 / Whisper。'
        },
        {
          title: '透明化可解釋評分與法律免責界線',
          detail: '明確以 30% 語音 + 30% 視覺 + 15% 唇音同步 + 25% 防詐語意加權並換算 trust_score = 100 - fake_probability，同時標明鑑識結果僅供風險預警參考，不構成法律證據。'
        }
      ],
      quickStart: {
        note: '啟動 FastAPI 後端後可檢視 http://localhost:8000/api/v1/health 與 Swagger 文件 http://localhost:8000/docs。',
        blocks: [
          {
            label: '啟動 DeepShield FastAPI 共用鑑識後端',
            lang: 'powershell',
            code: `cd DeepShield\\backend
python -m venv .venv
.\\.venv\\Scripts\\Activate.ps1
pip install -r requirements.txt
uvicorn main:app --reload --port 8000`
          }
        ]
      }
    }
  ]
};
