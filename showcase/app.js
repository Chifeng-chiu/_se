/* ==========================================================================
   SHOWCASE APP — interactions for the 115-1 software engineering report
   No build step. Everything runs from index.html + data.js + app.js.
   ========================================================================== */

(() => {
  'use strict';

  const S = window.SHOWCASE;
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));

  // Lucide removed brand icons, so the GitHub mark is inlined.
  const githubMark = (cls) => `<svg viewBox="0 0 24 24" fill="currentColor" class="${cls}" aria-hidden="true"><path d="M12 .297c-6.63 0-12 5.373-12 12 0 5.303 3.438 9.8 8.205 11.385.6.113.82-.258.82-.577 0-.285-.01-1.04-.015-2.04-3.338.724-4.042-1.61-4.042-1.61C4.422 18.07 3.633 17.7 3.633 17.7c-1.087-.744.084-.729.084-.729 1.205.084 1.838 1.236 1.838 1.236 1.07 1.835 2.809 1.305 3.495.998.108-.776.417-1.305.76-1.605-2.665-.3-5.466-1.332-5.466-5.93 0-1.31.465-2.38 1.235-3.22-.135-.303-.54-1.523.105-3.176 0 0 1.005-.322 3.3 1.23.96-.267 1.98-.399 3-.405 1.02.006 2.04.138 3 .405 2.28-1.552 3.285-1.23 3.285-1.23.645 1.653.24 2.873.12 3.176.765.84 1.23 1.91 1.23 3.22 0 4.61-2.805 5.625-5.475 5.92.42.36.81 1.096.81 2.22 0 1.606-.015 2.896-.015 3.286 0 .315.21.69.825.57C20.565 22.092 24 17.592 24 12.297c0-6.627-5.373-12-12-12"/></svg>`;

  const icon = (name, cls = 'w-4 h-4') =>
    name === 'github' ? githubMark(cls) : `<i data-lucide="${name}" class="${cls}"></i>`;

  const esc = (value) => String(value ?? '')
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&#039;');

  const refreshIcons = () => {
    if (window.lucide && typeof window.lucide.createIcons === 'function') {
      window.lucide.createIcons();
    }
  };

  const toneClass = {
    blue: 'text-blue-600 bg-blue-50 border-blue-100',
    emerald: 'text-emerald-600 bg-emerald-50 border-emerald-100',
    amber: 'text-amber-600 bg-amber-50 border-amber-100',
    indigo: 'text-indigo-600 bg-indigo-50 border-indigo-100',
    sky: 'text-sky-600 bg-sky-50 border-sky-100',
    rose: 'text-rose-600 bg-rose-50 border-rose-100'
  };

  let toastTimer = null;
  const toast = (message) => {
    const box = $('#toast');
    const text = $('#toast-text');
    if (!box || !text) return;
    text.textContent = message;
    box.classList.remove('hidden');
    refreshIcons();
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => box.classList.add('hidden'), 1900);
  };

  const copyText = async (value) => {
    try {
      if (navigator.clipboard && window.isSecureContext) {
        await navigator.clipboard.writeText(value);
      } else {
        const ta = document.createElement('textarea');
        ta.value = value;
        ta.style.position = 'fixed';
        ta.style.opacity = '0';
        document.body.appendChild(ta);
        ta.select();
        document.execCommand('copy');
        ta.remove();
      }
      toast('已複製到剪貼簿');
    } catch (error) {
      toast('複製失敗，請手動選取');
    }
  };

  /* ================= HERO ================= */
  function renderHero() {
    const signals = $('#hero-signals');
    if (signals) {
      signals.innerHTML = S.hero.signals.map((item) => `
        <div class="flex items-center justify-between gap-4 rounded-xl border border-slate-200/80 bg-white px-3.5 py-2.5">
          <span class="flex items-center gap-2.5">
            <span class="w-1.5 h-1.5 rounded-full ${item.tone === 'emerald' ? 'bg-emerald-500' : item.tone === 'amber' ? 'bg-amber-500' : item.tone === 'indigo' ? 'bg-indigo-500' : 'bg-blue-500'}"></span>
            <span class="font-mono text-[10px] tracking-[0.16em] text-slate-500">${esc(item.label)}</span>
          </span>
          <span class="font-mono text-[10px] font-semibold text-slate-800">${esc(item.value)}</span>
        </div>
      `).join('');
    }

    const bars = $('#hero-bars');
    if (bars) {
      bars.innerHTML = S.hero.bars.map((value, index) => `
        <div class="flex-1 rounded-t-[3px] ${index === S.hero.bars.length - 1 ? 'bg-accent' : 'bg-blue-200/80'}"
             style="height:${value}%"></div>
      `).join('');
    }
    refreshIcons();
  }

  /* ================= METRICS ================= */
  function renderMetrics() {
    const grid = $('#metrics-grid');
    if (!grid) return;

    grid.innerHTML = S.metrics.map((metric) => {
      const tone = toneClass[metric.accent] || toneClass.blue;
      if (metric.big) {
        return `
          <article class="metric-card ${metric.span} relative h-full rounded-3xl border border-slate-200/90 bg-white p-6 sm:p-7 shadow-sm overflow-hidden flex flex-col">
            <div class="absolute -right-16 -top-16 w-48 h-48 rounded-full bg-blue-100/70 blur-2xl"></div>
            <div class="relative flex items-start justify-between">
              <span class="inline-flex items-center gap-2 rounded-full border ${tone} px-3 py-1 text-[10px] font-mono tracking-[0.14em]">
                ${icon(metric.icon, 'w-3.5 h-3.5')} CORE UNITS
              </span>
              <span class="font-mono text-[10px] text-slate-300 tracking-[0.2em]">01 / 06</span>
            </div>
            <div class="relative mt-auto pt-10">
              <div class="font-display text-7xl sm:text-8xl font-black tracking-[-0.06em] leading-none">${esc(metric.value)}</div>
              <div class="mt-3 text-lg font-bold">${esc(metric.label)}</div>
              <p class="mt-1.5 text-[13px] leading-6 text-slate-500">${esc(metric.sub)}</p>
            </div>
            <div class="relative mt-6 flex flex-wrap gap-2">
              <span class="rounded-lg bg-slate-100 px-2.5 py-1 font-mono text-[9px] tracking-wider text-slate-500">HW1–HW10</span>
              <span class="rounded-lg bg-slate-100 px-2.5 py-1 font-mono text-[9px] tracking-wider text-slate-500">DEEPSHIELD</span>
              <span class="rounded-lg bg-slate-100 px-2.5 py-1 font-mono text-[9px] tracking-wider text-slate-500">DOCS</span>
            </div>
          </article>
        `;
      }

      return `
        <article class="metric-card ${metric.span} h-full rounded-3xl border border-slate-200/90 bg-white p-5 sm:p-6 shadow-sm flex flex-col">
          <div class="flex items-start justify-between gap-3">
            <span class="inline-flex h-9 w-9 items-center justify-center rounded-xl border ${tone}">
              ${icon(metric.icon, 'w-4 h-4')}
            </span>
            <span class="font-mono text-[9px] tracking-[0.18em] text-slate-300">${esc(metric.accent.toUpperCase())}</span>
          </div>
          <div class="mt-auto pt-6">
            <div class="font-display text-3xl sm:text-4xl font-black tracking-[-0.04em] leading-none">${esc(metric.value)}</div>
            <div class="mt-2 text-[13px] font-bold">${esc(metric.label)}</div>
            <p class="mt-1 text-[11px] leading-5 text-slate-500">${esc(metric.sub)}</p>
          </div>
        </article>
      `;
    }).join('');

    refreshIcons();
  }

  /* ================= DEEPSHIELD ================= */
  let dsMode = 0;

  function renderDeepshield() {
    const modeBox = $('#ds-modes');
    if (!modeBox) return;

    modeBox.innerHTML = S.deepshield.modes.map((mode, index) => `
      <button type="button" role="tab" aria-selected="${index === dsMode}"
              data-ds-mode="${index}"
              class="ds-mode-btn rounded-lg px-4 py-2.5 text-[12px] font-semibold text-slate-600">
        ${esc(mode.tab)}
      </button>
    `).join('');

    modeBox.addEventListener('click', (event) => {
      const button = event.target.closest('[data-ds-mode]');
      if (!button) return;
      const next = Number(button.dataset.dsMode);
      if (Number.isNaN(next) || next === dsMode) return;
      dsMode = next;
      $$('[data-ds-mode]', modeBox).forEach((item, index) => {
        item.setAttribute('aria-selected', String(index === dsMode));
      });
      paintDsPanel();
    });

    const weights = $('#ds-weights');
    if (weights) {
      weights.innerHTML = S.deepshield.analyzers.map((analyzer) => `
        <div>
          <div class="flex items-end justify-between gap-3">
            <div>
              <div class="text-[13px] font-bold">${esc(analyzer.name)}</div>
              <div class="font-mono text-[9px] tracking-[0.14em] text-slate-400 mt-0.5">${esc(analyzer.en)}</div>
            </div>
            <div class="font-display text-xl font-black text-slate-800">${analyzer.weight}<span class="text-xs text-slate-400 font-mono">%</span></div>
          </div>
          <div class="mt-2 h-2 rounded-full bg-slate-200/80 overflow-hidden">
            <div class="weight-bar h-full rounded-full ${analyzer.color}" data-weight="${analyzer.weight}"></div>
          </div>
          <p class="mt-2 text-[11px] leading-5 text-slate-500">${esc(analyzer.detail)}</p>
        </div>
      `).join('');
    }

    paintDsPanel();
  }

  function animateWeights() {
    const bars = $$('#ds-weights [data-weight]');
    bars.forEach((bar) => { bar.style.width = '0%'; });
    requestAnimationFrame(() => {
      requestAnimationFrame(() => {
        bars.forEach((bar) => { bar.style.width = `${bar.dataset.weight}%`; });
      });
    });
  }

  function paintDsPanel() {
    const mode = S.deepshield.modes[dsMode];
    if (!mode) return;

    const panel = $('#ds-mode-panel');
    if (panel) {
      panel.innerHTML = `
        <div class="kicker">${esc(mode.kicker)}</div>
        <h3 class="mt-2 text-2xl font-bold tracking-[-0.02em]">${esc(mode.title)}</h3>
        <p class="mt-2 text-sm leading-7 text-slate-600">${esc(mode.description)}</p>
      `;
    }

    const pipeline = $('#ds-pipeline');
    if (pipeline) {
      pipeline.innerHTML = mode.pipeline.map((step, index) => `
        <div class="rounded-xl border border-slate-200/80 bg-slate-50/80 px-4 py-3">
          <div class="flex items-center justify-between">
            <span class="inline-flex h-7 w-7 items-center justify-center rounded-lg bg-white border border-slate-200 text-slate-600">${icon(step.icon, 'w-3.5 h-3.5')}</span>
            <span class="font-mono text-[9px] text-slate-300">0${index + 1}</span>
          </div>
          <div class="mt-2 text-[12px] font-bold">${esc(step.label)}</div>
          <div class="mt-0.5 font-mono text-[9.5px] leading-4 text-slate-500">${esc(step.detail)}</div>
        </div>
      `).join('');
    }

    const code = $('#ds-code');
    if (code) code.textContent = mode.code;

    animateWeights();
    refreshIcons();
  }

  /* ================= DIVISION TABS ================= */
  const divisionTabs = [
    { id: 'system', label: '系統架構與基建', en: 'SYSTEMS & INFRASTRUCTURE', icon: 'server-cog' },
    { id: 'quality', label: '品質保證與形式驗證', en: 'QUALITY & VERIFICATION', icon: 'badge-check' },
    { id: 'ai', label: 'AI、邊緣部署與前瞻實驗室', en: 'AI, EDGE & APPLIED LABS', icon: 'sparkles' }
  ];

  function renderDivisionTabs() {
    const host = $('#division-tabs');
    if (!host) return;

    host.innerHTML = divisionTabs.map((tab, index) => `
      <button type="button" role="tab" data-tab="${tab.id}" aria-selected="${index === 0}"
              class="tab-btn flex-1 rounded-xl border border-transparent px-4 py-3.5 text-left">
        <span class="flex items-center gap-2.5">
          ${icon(tab.icon, 'w-4 h-4')}
          <span>
            <span class="block text-[13px] font-bold">${esc(tab.label)}</span>
            <span class="block font-mono text-[9px] tracking-[0.14em] opacity-60 mt-0.5">${esc(tab.en)}</span>
          </span>
        </span>
      </button>
    `).join('');

    host.addEventListener('click', (event) => {
      const button = event.target.closest('[data-tab]');
      if (!button) return;
      const target = button.dataset.tab;
      $$('[data-tab]', host).forEach((item) => {
        item.setAttribute('aria-selected', String(item === button));
      });
      $$('.tab-pane').forEach((pane) => {
        pane.classList.toggle('hidden', pane.id !== `tab-${target}`);
      });
      refreshIcons();
    });
  }

  /* ================= HW5 ARCHITECTURE ================= */
  let hw5Active = 'nginx';

  const hw5ById = (id) => S.hw5Nodes.find((node) => node.id === id);

  function hw5NodeButton(node) {
    return `
      <button type="button" data-node="${node.id}"
              class="arch-node ${node.id === hw5Active ? 'active' : ''} w-full rounded-2xl px-4 py-3.5">
        <div class="flex items-center justify-between gap-3">
          <span class="inline-flex items-center gap-2.5 min-w-0">
            <span class="inline-flex h-8 w-8 shrink-0 items-center justify-center rounded-lg bg-slate-100 text-slate-600">
              ${icon(node.icon, 'w-4 h-4')}
            </span>
            <span class="min-w-0">
              <span class="block text-[12.5px] font-bold truncate">${esc(node.name)}</span>
              <span class="block font-mono text-[9px] text-slate-400 truncate">${esc(node.tech)}</span>
            </span>
          </span>
          <span class="shrink-0 rounded-md bg-slate-100 px-2 py-1 font-mono text-[9.5px] font-semibold text-slate-600">${esc(node.port)}</span>
        </div>
      </button>
    `;
  }

  function renderHw5() {
    const diagram = $('#hw5-diagram');
    if (!diagram) return;

    const connectSvg = (paths) => `
      <svg viewBox="0 0 800 44" preserveAspectRatio="none" class="w-full h-full" aria-hidden="true">
        ${paths.map((d) => `<path d="${d}" fill="none" class="arch-link" />`).join('')}
      </svg>
    `;

    diagram.innerHTML = `
      <div class="flex flex-col items-center">
        <div class="w-full max-w-sm">${hw5NodeButton(hw5ById('browser'))}</div>
        <div class="h-6 w-px bg-slate-300"></div>
        <div class="w-full max-w-sm">${hw5NodeButton(hw5ById('nginx'))}</div>
        <div class="w-full max-w-2xl h-10 my-1">
          ${connectSvg(['M400 0 V18 H200 V44', 'M400 0 V18 H600 V44'])}
        </div>
        <div class="grid sm:grid-cols-2 gap-3 w-full max-w-2xl">
          ${hw5NodeButton(hw5ById('fastapi'))}
          ${hw5NodeButton(hw5ById('node'))}
        </div>
        <div class="w-full max-w-2xl h-10 my-1">
          ${connectSvg(['M200 0 V18 H400 V44', 'M600 0 V18 H400 V44'])}
        </div>
        <div class="w-full max-w-sm">${hw5NodeButton(hw5ById('postgres'))}</div>
        <div class="mt-4 flex items-center gap-3">
          <span class="h-px w-10 bg-slate-300"></span>
          <span class="font-mono text-[9px] tracking-[0.16em] text-slate-400">DATABASE GUI</span>
          <span class="h-px w-10 bg-slate-300"></span>
        </div>
        <div class="w-full max-w-sm mt-3">${hw5NodeButton(hw5ById('adminer'))}</div>
      </div>
    `;

    diagram.addEventListener('click', (event) => {
      const button = event.target.closest('[data-node]');
      if (!button) return;
      hw5Active = button.dataset.node;
      $$('[data-node]', diagram).forEach((item) => {
        item.classList.toggle('active', item.dataset.node === hw5Active);
      });
      paintHw5Detail();
    });

    paintHw5Detail();
  }

  function paintHw5Detail() {
    const host = $('#hw5-detail');
    const node = hw5ById(hw5Active);
    if (!host || !node) return;

    host.innerHTML = `
      <div class="grid lg:grid-cols-12 gap-4 rounded-2xl border border-slate-200/80 bg-white p-4 sm:p-5">
        <div class="lg:col-span-5">
          <div class="flex items-center gap-2">
            <span class="inline-flex h-8 w-8 items-center justify-center rounded-lg bg-blue-50 text-blue-600 border border-blue-100">${icon(node.icon, 'w-4 h-4')}</span>
            <span class="rounded-md bg-slate-900 px-2 py-1 font-mono text-[10px] text-white">${esc(node.port)}</span>
          </div>
          <h4 class="mt-3 text-lg font-bold">${esc(node.name)}</h4>
          <div class="mt-0.5 font-mono text-[10px] text-slate-400">${esc(node.tech)}</div>
          <div class="mt-3 inline-flex rounded-full bg-blue-50 border border-blue-100 px-3 py-1 text-[10px] font-semibold text-blue-700">${esc(node.role)}</div>
          <p class="mt-3 text-[12.5px] leading-6 text-slate-600">${esc(node.detail)}</p>
        </div>
        <div class="lg:col-span-7">
          <div class="flex items-center justify-between mb-2">
            <span class="font-mono text-[10px] tracking-[0.16em] text-slate-400">CONFIG / FLOW</span>
            <button data-copy-node class="text-slate-400 hover:text-ink transition" aria-label="複製節點設定">${icon('copy', 'w-3.5 h-3.5')}</button>
          </div>
          <pre class="code-block rounded-xl bg-slate-950 text-slate-200 p-4 overflow-auto code-scroll"><code>${esc(node.config)}</code></pre>
        </div>
      </div>
    `;

    const copyButton = $('[data-copy-node]', host);
    if (copyButton) copyButton.addEventListener('click', () => copyText(node.config));
    refreshIcons();
  }

  /* ================= TIMELINE ================= */
  function renderTimeline() {
    const host = $('#timeline');
    if (!host) return;

    host.innerHTML = S.timeline.map((item) => `
      <article class="rounded-2xl border border-slate-200/90 bg-white p-5 shadow-sm flex flex-col">
        <div class="flex items-center justify-between">
          <span class="rounded-md bg-ink text-white px-2.5 py-1 font-mono text-[10px] font-semibold">${esc(item.badge)}</span>
          <span class="font-mono text-[9px] tracking-[0.14em] text-slate-400">${esc(item.kicker)}</span>
        </div>
        <h4 class="mt-4 text-lg font-bold">${esc(item.title)}</h4>
        <div class="mt-0.5 text-[12px] text-slate-500">${esc(item.subtitle)}</div>
        <p class="mt-3 text-[12px] leading-6 text-slate-600 flex-1">${esc(item.description)}</p>
        <ul class="mt-4 space-y-1.5">
          ${item.points.map((point) => `
            <li class="flex items-start gap-2 text-[11.5px] text-slate-600">
              <span class="mt-1.5 w-1 h-1 rounded-full bg-accent shrink-0"></span>${esc(point)}
            </li>
          `).join('')}
        </ul>
        <button data-project="${item.id}" class="project-link mt-5 inline-flex items-center justify-center gap-1.5 rounded-xl border border-slate-200 px-3 py-2 text-[11.5px] font-semibold hover:border-blue-200 hover:text-accent transition">
          查看詳情 ${icon('arrow-up-right', 'w-3.5 h-3.5')}
        </button>
      </article>
    `).join('');

    refreshIcons();
  }

  /* ================= CAROUSEL ================= */
  function buildCarousel(host, shots, folder) {
    if (!host) return;

    const gallery = shots.map((shot) => ({
      src: `../${folder}/${shot.file}`,
      title: shot.title,
      caption: shot.caption
    }));

    let index = 0;

    host.innerHTML = `
      <div class="rounded-2xl border border-slate-200 bg-slate-950 overflow-hidden">
        <div class="flex items-center justify-between px-4 py-2.5 bg-slate-900 border-b border-slate-800">
          <div class="flex items-center gap-1.5">
            <span class="w-2.5 h-2.5 rounded-full bg-rose-400"></span>
            <span class="w-2.5 h-2.5 rounded-full bg-amber-400"></span>
            <span class="w-2.5 h-2.5 rounded-full bg-emerald-400"></span>
          </div>
          <span class="font-mono text-[9px] tracking-[0.18em] text-slate-400" data-carousel-label>SCREENSHOT VIEWER</span>
          <span class="font-mono text-[9px] text-slate-500" data-carousel-count></span>
        </div>

        <div class="relative aspect-video bg-slate-950 group">
          <img data-carousel-img src="" alt="" class="w-full h-full object-contain" loading="eager" />
          <div data-carousel-fallback class="fallback-img hidden">
            ${icon('image-off', 'w-7 h-7')}
            <span class="text-xs">截圖載入失敗</span>
            <span class="font-mono text-[10px] text-slate-600">${esc(folder)}</span>
          </div>

          <button data-carousel-prev class="absolute left-3 top-1/2 -translate-y-1/2 w-9 h-9 rounded-full bg-black/50 hover:bg-black/70 text-white grid place-items-center transition opacity-0 group-hover:opacity-100 focus:opacity-100" aria-label="上一張">${icon('chevron-left', 'w-5 h-5')}</button>
          <button data-carousel-next class="absolute right-3 top-1/2 -translate-y-1/2 w-9 h-9 rounded-full bg-black/50 hover:bg-black/70 text-white grid place-items-center transition opacity-0 group-hover:opacity-100 focus:opacity-100" aria-label="下一張">${icon('chevron-right', 'w-5 h-5')}</button>

          <button data-carousel-zoom class="absolute bottom-3 right-3 inline-flex items-center gap-1.5 rounded-full bg-black/50 hover:bg-black/70 text-white px-3 py-1.5 text-[10px] font-semibold transition">
            ${icon('maximize-2', 'w-3.5 h-3.5')} 點擊放大
          </button>
        </div>
      </div>

      <div class="mt-3 flex items-start justify-between gap-4">
        <div class="min-w-0">
          <div class="text-[13px] font-bold" data-carousel-title></div>
          <p class="mt-0.5 text-[11.5px] leading-5 text-slate-500" data-carousel-caption></p>
        </div>
        <span class="hidden sm:inline-flex shrink-0 items-center gap-1.5 rounded-full border border-slate-200 px-2.5 py-1 font-mono text-[9px] text-slate-400">
          ${icon('mouse-pointer-2', 'w-3 h-3')} CLICK
        </span>
      </div>

      <div data-carousel-thumbs class="mt-3 grid grid-cols-5 gap-2"></div>
    `;

    const img = $('[data-carousel-img]', host);
    const fallback = $('[data-carousel-fallback]', host);
    const title = $('[data-carousel-title]', host);
    const caption = $('[data-carousel-caption]', host);
    const label = $('[data-carousel-label]', host);
    const count = $('[data-carousel-count]', host);
    const thumbs = $('[data-carousel-thumbs]', host);

    if (shots.length < 5) {
      thumbs.className = 'mt-3 grid gap-2';
      thumbs.style.gridTemplateColumns = `repeat(${shots.length}, minmax(0, 1fr))`;
    }

    thumbs.innerHTML = gallery.map((shot, i) => `
      <button type="button" data-thumb="${i}" class="thumb rounded-lg overflow-hidden border-2 border-transparent bg-slate-100" aria-label="${esc(shot.title)}">
        <img src="${esc(shot.src)}" alt="${esc(shot.title)}" class="w-full aspect-video object-cover" loading="lazy" />
      </button>
    `).join('');

    function paint() {
      const shot = gallery[index];
      img.src = shot.src;
      img.alt = shot.title;
      title.textContent = shot.title;
      caption.textContent = shot.caption;
      label.textContent = folder === 'HW3/screenshots' ? 'NBA TRACKER / LIVE UI' : 'KINMEN 3D / LIVE UI';
      count.textContent = `${String(index + 1).padStart(2, '0')} / ${String(gallery.length).padStart(2, '0')}`;
      $$('[data-thumb]', thumbs).forEach((button) => {
        button.classList.toggle('active', Number(button.dataset.thumb) === index);
      });
    }

    function move(delta) {
      index = (index + delta + gallery.length) % gallery.length;
      paint();
    }

    img.addEventListener('error', () => {
      img.classList.add('hidden');
      fallback.classList.remove('hidden');
    });
    img.addEventListener('load', () => {
      img.classList.remove('hidden');
      fallback.classList.add('hidden');
    });

    $('[data-carousel-prev]', host).addEventListener('click', () => move(-1));
    $('[data-carousel-next]', host).addEventListener('click', () => move(1));
    $('[data-carousel-zoom]', host).addEventListener('click', () => openLightbox(gallery, index));
    img.addEventListener('click', () => openLightbox(gallery, index));
    thumbs.addEventListener('click', (event) => {
      const button = event.target.closest('[data-thumb]');
      if (!button) return;
      index = Number(button.dataset.thumb);
      paint();
    });

    paint();
  }

  function renderHw3() {
    buildCarousel($('#hw3-carousel'), S.hw3.screenshots, 'HW3/screenshots');

    const highlights = $('#hw3-highlights');
    if (highlights) {
      highlights.innerHTML = S.hw3.highlights.map((item) => `
        <div class="flex items-start gap-3">
          <span class="mt-0.5 inline-flex h-7 w-7 shrink-0 items-center justify-center rounded-lg bg-white border border-slate-200 text-slate-600">${icon(item.icon, 'w-3.5 h-3.5')}</span>
          <div>
            <div class="text-[12.5px] font-bold">${esc(item.title)}</div>
            <div class="mt-0.5 text-[11px] leading-5 text-slate-500">${esc(item.text)}</div>
          </div>
        </div>
      `).join('');
    }
    refreshIcons();
  }

  /* ================= HW6 ================= */
  function renderHw6() {
    const host = $('#hw6-grid');
    if (!host) return;

    host.innerHTML = S.hw6.map((module) => `
      <article class="rounded-2xl border border-slate-200/90 bg-white p-4 hover:border-blue-200 hover:shadow-sm transition">
        <div class="flex items-center justify-between">
          <span class="font-mono text-[10px] font-semibold text-slate-300">${esc(module.no)}</span>
          <span class="rounded-md bg-slate-100 px-2 py-0.5 font-mono text-[8.5px] tracking-wider text-slate-500">${esc(module.tag)}</span>
        </div>
        <div class="mt-3 inline-flex h-8 w-8 items-center justify-center rounded-lg bg-blue-50 border border-blue-100 text-blue-600">${icon(module.icon, 'w-4 h-4')}</div>
        <h4 class="mt-2.5 text-[13px] font-bold">${esc(module.title)}</h4>
        <p class="mt-1 text-[11px] leading-5 text-slate-500">${esc(module.text)}</p>
      </article>
    `).join('');

    refreshIcons();
  }

  /* ================= HW10 ================= */
  function renderHw10() {
    const host = $('#hw10-card');
    if (!host) return;

    host.innerHTML = `
      <div class="rounded-2xl bg-slate-950 text-slate-200 p-5 shadow-soft overflow-hidden">
        <div class="flex items-center justify-between">
          <span class="font-mono text-[10px] tracking-[0.16em] text-slate-400">LEAN 4 / THEOREM PROVER</span>
          <span class="inline-flex items-center gap-1.5 rounded-full bg-emerald-500/10 border border-emerald-500/20 px-2.5 py-1 font-mono text-[9px] text-emerald-400">
            <span class="w-1.5 h-1.5 rounded-full bg-emerald-400"></span>0 ERROR
          </span>
        </div>
        <p class="mt-3 text-[12px] leading-6 text-slate-400">${esc(S.hw10.description)}</p>
        <pre class="code-block mt-4 max-h-[300px] overflow-auto code-scroll rounded-xl bg-black/30 p-4 text-slate-300"><code data-hw10-code></code></pre>
        <div class="mt-4 flex flex-wrap gap-2">
          ${S.hw10.stats.map((stat) => `<span class="rounded-md bg-emerald-500/10 border border-emerald-500/20 px-2.5 py-1 font-mono text-[9.5px] text-emerald-400">${esc(stat)}</span>`).join('')}
        </div>
      </div>
    `;

    const code = $('[data-hw10-code]', host);
    if (code) code.textContent = S.hw10.code;
    refreshIcons();
  }

  /* ================= HW7 ================= */
  function renderHw7() {
    buildCarousel($('#hw7-static'), S.hw7.screenshots, 'HW7/screenshots');

    const liveButton = $('#hw7-live-btn');
    const staticButton = $('#hw7-static-btn');
    const staticPane = $('#hw7-static');
    const liveWrap = $('#hw7-live-wrap');
    const iframeHost = $('#hw7-iframe-host');

    if (!liveButton || !staticButton || !staticPane || !liveWrap || !iframeHost) return;

    liveButton.addEventListener('click', () => {
      staticPane.classList.add('hidden');
      liveWrap.classList.remove('hidden');
      liveButton.classList.add('hidden');
      staticButton.classList.remove('hidden');

      if (!iframeHost.querySelector('iframe')) {
        const loading = $('#hw7-iframe-loading');
        const frame = document.createElement('iframe');
        frame.src = S.hw7.localFrame;
        frame.title = '金門 3D 暗空互動地圖';
        frame.className = 'absolute inset-0 w-full h-full border-0';
        frame.loading = 'eager';
        frame.allow = 'fullscreen; autoplay';
        frame.addEventListener('load', () => {
          if (loading) loading.classList.add('hidden');
        });
        iframeHost.appendChild(frame);
      }
      refreshIcons();
    });

    staticButton.addEventListener('click', () => {
      const frame = iframeHost.querySelector('iframe');
      if (frame) frame.remove();
      liveWrap.classList.add('hidden');
      staticPane.classList.remove('hidden');
      liveButton.classList.remove('hidden');
      staticButton.classList.add('hidden');
      refreshIcons();
    });

    const copyWrangler = $('#copy-wrangler');
    if (copyWrangler) copyWrangler.addEventListener('click', () => copyText('wrangler deploy'));
  }

  /* ================= HW9 ================= */
  let hw9Step = 0;

  function renderHw9() {
    const stepper = $('#hw9-stepper');
    if (!stepper) return;

    stepper.innerHTML = S.hw9.steps.map((step, index) => `
      <button type="button" data-step="${index}"
              class="step-btn inline-flex items-center gap-2 rounded-xl border border-slate-200 bg-white px-3 py-2 text-[11px] font-semibold text-slate-600">
        <span class="font-mono text-[9px] opacity-60">0${step.n}</span>${esc(step.title)}
      </button>
    `).join('');

    stepper.addEventListener('click', (event) => {
      const button = event.target.closest('[data-step]');
      if (!button) return;
      hw9Step = Number(button.dataset.step);
      paintHw9();
    });

    paintHw9();
  }

  function paintHw9() {
    const detail = $('#hw9-detail');
    const steps = $$('#hw9-stepper [data-step]');
    const step = S.hw9.steps[hw9Step];
    if (!detail || !step) return;

    steps.forEach((button) => {
      button.classList.toggle('active', Number(button.dataset.step) === hw9Step);
    });

    detail.innerHTML = `
      <div class="rounded-2xl border border-slate-200/90 bg-slate-50/60 p-5">
        <div class="flex items-start justify-between gap-4">
          <div>
            <div class="font-mono text-[9.5px] tracking-[0.16em] text-slate-400">STEP 0${step.n} / ${esc(step.en)}</div>
            <h4 class="mt-1.5 text-lg font-bold">${esc(step.title)}</h4>
          </div>
          <span class="font-display text-3xl font-black text-slate-200">0${step.n}</span>
        </div>
        <p class="mt-2 text-[12.5px] leading-6 text-slate-600">${esc(step.summary)}</p>
        <ul class="mt-3 grid sm:grid-cols-3 gap-2">
          ${step.bullets.map((bullet) => `
            <li class="flex items-start gap-2 rounded-lg bg-white border border-slate-200/80 px-3 py-2 text-[10.5px] leading-5 text-slate-600">
              <span class="mt-1.5 w-1 h-1 rounded-full bg-accent shrink-0"></span>${esc(bullet)}
            </li>
          `).join('')}
        </ul>
        <div class="mt-3 flex items-center justify-between gap-3 rounded-lg bg-slate-950 px-3.5 py-2.5">
          <code class="font-mono text-[10.5px] text-blue-300 truncate">$ ${esc(step.command)}</code>
          <button data-copy-step class="text-slate-400 hover:text-white transition shrink-0" aria-label="複製指令">${icon('copy', 'w-3.5 h-3.5')}</button>
        </div>
      </div>
    `;

    const copyButton = $('[data-copy-step]', detail);
    if (copyButton) copyButton.addEventListener('click', () => copyText(step.command));
    refreshIcons();
  }

  /* ================= HW8 ================= */
  function renderHw8() {
    const host = $('#hw8-terminal');
    if (!host) return;

    host.innerHTML = `
      <div class="rounded-2xl bg-slate-950 overflow-hidden border border-slate-800 shadow-soft">
        <div class="flex items-center gap-2 px-4 py-2.5 bg-slate-900 border-b border-slate-800">
          <span class="w-2.5 h-2.5 rounded-full bg-rose-400"></span>
          <span class="w-2.5 h-2.5 rounded-full bg-amber-400"></span>
          <span class="w-2.5 h-2.5 rounded-full bg-emerald-400"></span>
          <span class="ml-2 font-mono text-[9.5px] text-slate-500">bash — pyvision-bot</span>
        </div>
        <div class="p-4">
          <div class="flex items-center justify-between gap-3">
            <code class="font-mono text-[12px] text-emerald-300 truncate"><span class="text-slate-500">$</span> ${esc(S.hw8.command)}</code>
            <button id="copy-hw8" class="shrink-0 inline-flex items-center gap-1.5 rounded-lg bg-white/10 hover:bg-white/20 text-white px-2.5 py-1.5 text-[10px] font-semibold transition">
              ${icon('copy', 'w-3 h-3')} 一鍵複製
            </button>
          </div>
          <div class="mt-3 font-mono text-[10px] leading-5 text-slate-500">
            <div>Collecting pyvision-bot</div>
            <div>Successfully installed pyvision-bot-0.1.0</div>
          </div>
        </div>
      </div>
      <div class="mt-4 grid grid-cols-2 gap-2">
        ${S.hw8.features.map((feature) => `
          <div class="rounded-xl border border-slate-200/80 bg-slate-50/70 p-3">
            <div class="text-slate-600">${icon(feature.icon, 'w-4 h-4')}</div>
            <div class="mt-1.5 text-[11px] font-bold leading-4">${esc(feature.title)}</div>
            <div class="mt-0.5 text-[9.5px] leading-4 text-slate-500">${esc(feature.text)}</div>
          </div>
        `).join('')}
      </div>
    `;

    const copyButton = $('#copy-hw8');
    if (copyButton) copyButton.addEventListener('click', () => copyText(S.hw8.command));
    refreshIcons();
  }

  /* ================= STACK & MINDSET ================= */
  function renderStack() {
    const host = $('#stack-grid');
    if (host) {
      host.innerHTML = S.stack.map((group) => `
        <article class="rounded-2xl border border-slate-200/90 bg-white p-5 shadow-sm">
          <div class="inline-flex h-9 w-9 items-center justify-center rounded-xl bg-slate-50 border border-slate-200 text-slate-600">${icon(group.icon, 'w-4 h-4')}</div>
          <h4 class="mt-3 text-[13px] font-bold">${esc(group.title)}</h4>
          <div class="mt-3 flex flex-wrap gap-1.5">
            ${group.items.map((item) => `
              <span class="rounded-md bg-slate-50 border border-slate-200/80 px-2 py-1 font-mono text-[9.5px] text-slate-600">${esc(item)}</span>
            `).join('')}
          </div>
        </article>
      `).join('');
    }

    const mindset = $('#mindset-grid');
    if (mindset) {
      mindset.innerHTML = S.mindset.map((item) => `
        <article class="rounded-3xl border border-slate-200/90 bg-white p-6 shadow-sm hover:shadow-soft transition">
          <div class="flex items-center justify-between">
            <span class="inline-flex h-10 w-10 items-center justify-center rounded-xl bg-blue-50 border border-blue-100 text-blue-600">${icon(item.icon, 'w-5 h-5')}</span>
            <span class="font-display text-3xl font-black text-slate-200">${esc(item.no)}</span>
          </div>
          <h4 class="mt-4 text-lg font-bold">${esc(item.title)}</h4>
          <p class="mt-2 text-[12.5px] leading-6 text-slate-600">${esc(item.text)}</p>
          <ul class="mt-4 space-y-2 border-t border-slate-100 pt-4">
            ${item.points.map((point) => `
              <li class="flex items-start gap-2 text-[11px] leading-5 text-slate-500">
                <span class="mt-1.5 w-1 h-1 rounded-full bg-accent shrink-0"></span>${esc(point)}
              </li>
            `).join('')}
          </ul>
        </article>
      `).join('');
    }

    refreshIcons();
  }

  function renderFooterLinks() {
    const host = $('#footer-links');
    if (!host) return;

    host.innerHTML = S.footerLinks.map((link) => `
      <a href="${esc(link.href)}" target="_blank" rel="noopener"
         class="group rounded-3xl border border-slate-200/90 bg-white p-6 shadow-sm hover:shadow-soft hover:border-blue-200 transition">
        <div class="flex items-center justify-between">
          <span class="inline-flex h-10 w-10 items-center justify-center rounded-xl bg-slate-50 border border-slate-200 text-slate-600 group-hover:text-accent group-hover:border-blue-200 transition">${icon(link.icon, 'w-5 h-5')}</span>
          <span class="text-slate-300 group-hover:text-accent transition">${icon('arrow-up-right', 'w-4 h-4')}</span>
        </div>
        <div class="mt-5 font-mono text-[9px] tracking-[0.18em] text-slate-400">${esc(link.kicker)}</div>
        <h4 class="mt-1.5 text-lg font-bold">${esc(link.title)}</h4>
        <p class="mt-1 text-[12px] leading-5 text-slate-500">${esc(link.text)}</p>
        <div class="mt-4 font-mono text-[10px] text-slate-400 group-hover:text-accent transition truncate">${esc(link.label)}</div>
      </a>
    `).join('');

    refreshIcons();
  }

  /* ================= LIGHTBOX ================= */
  const lightboxState = { open: false, gallery: [], index: 0 };

  function openLightbox(gallery, index) {
    const box = $('#lightbox');
    if (!box) return;
    lightboxState.open = true;
    lightboxState.gallery = gallery;
    lightboxState.index = index;
    paintLightbox();
    box.classList.remove('hidden-lb');
    box.setAttribute('aria-hidden', 'false');
    document.body.classList.add('lightbox-open');
    refreshIcons();
  }

  function paintLightbox() {
    const gallery = lightboxState.gallery;
    const shot = gallery[lightboxState.index];
    if (!shot) return;

    const image = $('#lb-img');
    const title = $('#lb-title');
    const caption = $('#lb-caption');
    const counter = $('#lb-counter');
    const prev = $('#lb-prev');
    const next = $('#lb-next');

    image.src = shot.src;
    image.alt = shot.title;
    title.textContent = shot.title;
    caption.textContent = shot.caption || '';
    counter.textContent = `${String(lightboxState.index + 1).padStart(2, '0')} / ${String(gallery.length).padStart(2, '0')}`;
    const multiple = gallery.length > 1;
    prev.classList.toggle('hidden', !multiple);
    next.classList.toggle('hidden', !multiple);
  }

  function closeLightbox() {
    const box = $('#lightbox');
    if (!box) return;
    lightboxState.open = false;
    box.classList.add('hidden-lb');
    box.setAttribute('aria-hidden', 'true');
    document.body.classList.remove('lightbox-open');
  }

  function moveLightbox(delta) {
    const gallery = lightboxState.gallery;
    if (!gallery.length) return;
    lightboxState.index = (lightboxState.index + delta + gallery.length) % gallery.length;
    paintLightbox();
  }

  /* ================= PROJECT MODAL ================= */
  let modalOpen = false;

  function openProject(key) {
    const project = S.projects[key];
    if (!project) return;

    const modal = $('#project-modal');
    if (!modal) return;

    $('#pm-kicker').textContent = project.kicker;
    $('#pm-title').textContent = project.title;
    $('#pm-subtitle').textContent = project.subtitle;

    $('#pm-stack').innerHTML = (project.stack || []).map((item) => `
      <span class="rounded-md bg-slate-100 border border-slate-200/80 px-2.5 py-1 font-mono text-[10px] text-slate-600">${esc(item)}</span>
    `).join('');

    $('#pm-highlights').innerHTML = (project.highlights || []).map((item) => `
      <div class="flex items-start gap-3">
        <span class="mt-0.5 inline-flex h-6 w-6 shrink-0 items-center justify-center rounded-full bg-blue-50 text-blue-600 border border-blue-100">${icon('check', 'w-3.5 h-3.5')}</span>
        <p class="text-[12.5px] leading-6 text-slate-600">${esc(item)}</p>
      </div>
    `).join('');

    const commandWrap = $('#pm-command-wrap');
    if (project.command) {
      commandWrap.classList.remove('hidden');
      $('#pm-command').textContent = project.command;
    } else {
      commandWrap.classList.add('hidden');
    }

    const linkWrap = $('#pm-link-wrap');
    if (project.link) {
      linkWrap.innerHTML = `
        <a href="${esc(project.link)}" target="_blank" rel="noopener"
           class="inline-flex items-center gap-2 rounded-full bg-ink text-white px-4 py-2.5 text-xs font-semibold hover:bg-slate-800 transition">
          ${icon('external-link', 'w-3.5 h-3.5')} 開啟相關連結
        </a>
      `;
    } else {
      linkWrap.innerHTML = '';
    }

    modalOpen = true;
    modal.classList.remove('hidden-modal');
    modal.setAttribute('aria-hidden', 'false');
    document.body.classList.add('modal-open');
    refreshIcons();
  }

  function closeProject() {
    const modal = $('#project-modal');
    if (!modal) return;
    modalOpen = false;
    modal.classList.add('hidden-modal');
    modal.setAttribute('aria-hidden', 'true');
    document.body.classList.remove('modal-open');
  }

  function bindProjectLinks() {
    document.addEventListener('click', (event) => {
      const trigger = event.target.closest('.project-link, [data-project]');
      if (!trigger) return;
      const key = trigger.dataset.project;
      if (!key) return;
      event.preventDefault();
      openProject(key);
    });
  }

  /* ================= SECTION NAVIGATION ================= */
  const sections = $$('main section[data-section]');
  let activeSection = 0;

  function buildSectionDots() {
    const host = $('#section-dots');
    if (!host) return;
    host.innerHTML = sections.map((section, index) => `
      <button type="button" class="section-dot ${index === 0 ? 'active' : ''}"
              data-section-index="${index}" aria-label="${esc(section.dataset.section)}">
        <span>${esc(section.dataset.section)}</span>
      </button>
    `).join('');

    host.addEventListener('click', (event) => {
      const dot = event.target.closest('[data-section-index]');
      if (!dot) return;
      goToSection(Number(dot.dataset.sectionIndex));
    });
  }

  function goToSection(index) {
    const target = sections[Math.max(0, Math.min(sections.length - 1, index))];
    if (!target) return;
    activeSection = sections.indexOf(target);
    target.scrollIntoView({ behavior: 'smooth', block: 'start' });
    paintSectionDots();
  }

  function paintSectionDots() {
    $$('#section-dots [data-section-index]').forEach((dot) => {
      dot.classList.toggle('active', Number(dot.dataset.sectionIndex) === activeSection);
    });
  }

  function watchSections() {
    if (!('IntersectionObserver' in window)) return;

    const observer = new IntersectionObserver((entries) => {
      const visible = entries
        .filter((entry) => entry.isIntersecting)
        .sort((a, b) => b.intersectionRatio - a.intersectionRatio);
      if (!visible.length) return;
      const index = sections.indexOf(visible[0].target);
      if (index >= 0 && index !== activeSection) {
        activeSection = index;
        paintSectionDots();
      }
    }, { rootMargin: '-42% 0px -48% 0px', threshold: [0, 0.15, 0.4, 0.75] });

    sections.forEach((section) => observer.observe(section));
  }

  function watchReveal() {
    const items = $$('.reveal');
    if (!('IntersectionObserver' in window)) {
      items.forEach((item) => item.classList.add('is-visible'));
      return;
    }
    const observer = new IntersectionObserver((entries) => {
      entries.forEach((entry) => {
        if (entry.isIntersecting) {
          entry.target.classList.add('is-visible');
          observer.unobserve(entry.target);
        }
      });
    }, { rootMargin: '0px 0px -12% 0px', threshold: 0.08 });
    items.forEach((item) => observer.observe(item));
  }

  function updateProgress() {
    const bar = $('#progress-bar');
    if (!bar) return;
    const doc = document.documentElement;
    const max = doc.scrollHeight - window.innerHeight;
    const percent = max > 0 ? (window.scrollY / max) * 100 : 0;
    bar.style.width = `${Math.min(100, Math.max(0, percent))}%`;
  }

  /* ================= KEYBOARD ================= */
  function bindKeyboard() {
    document.addEventListener('keydown', (event) => {
      const key = event.key;

      if (lightboxState.open) {
        if (key === 'Escape') { event.preventDefault(); closeLightbox(); }
        else if (key === 'ArrowLeft') { event.preventDefault(); moveLightbox(-1); }
        else if (key === 'ArrowRight') { event.preventDefault(); moveLightbox(1); }
        return;
      }

      if (modalOpen) {
        if (key === 'Escape') { event.preventDefault(); closeProject(); }
        return;
      }

      const isNext = key === 'PageDown' || key === 'ArrowDown';
      const isPrev = key === 'PageUp' || key === 'ArrowUp';

      if (isNext || isPrev) {
        const active = document.activeElement;
        if (active && ['INPUT', 'TEXTAREA', 'SELECT'].includes(active.tagName)) return;
        event.preventDefault();
        goToSection(activeSection + (isNext ? 1 : -1));
        return;
      }

      if (key === 'Home') {
        event.preventDefault();
        goToSection(0);
      } else if (key === 'End') {
        event.preventDefault();
        goToSection(sections.length - 1);
      }
    });
  }

  /* ================= INIT ================= */
  function init() {
    renderHero();
    renderMetrics();
    renderDeepshield();
    renderDivisionTabs();
    renderHw5();
    renderTimeline();
    renderHw3();
    renderHw6();
    renderHw10();
    renderHw7();
    renderHw9();
    renderHw8();
    renderStack();
    renderFooterLinks();

    buildSectionDots();
    watchSections();
    watchReveal();
    bindKeyboard();
    bindProjectLinks();

    $('#lb-close')?.addEventListener('click', closeLightbox);
    $('#lb-prev')?.addEventListener('click', () => moveLightbox(-1));
    $('#lb-next')?.addEventListener('click', () => moveLightbox(1));
    $('#lightbox')?.addEventListener('click', (event) => {
      if (event.target === event.currentTarget) closeLightbox();
    });
    $('#lb-img')?.addEventListener('click', (event) => event.stopPropagation());

    $('#pm-close')?.addEventListener('click', closeProject);
    $('#project-modal')?.addEventListener('click', (event) => {
      if (event.target === event.currentTarget) closeProject();
    });
    $('#pm-copy')?.addEventListener('click', () => {
      const command = $('#pm-command')?.textContent || '';
      if (command) copyText(command);
    });

    window.addEventListener('scroll', updateProgress, { passive: true });
    window.addEventListener('resize', updateProgress);
    updateProgress();

    refreshIcons();
    setTimeout(refreshIcons, 400);
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', init);
  } else {
    init();
  }
})();
