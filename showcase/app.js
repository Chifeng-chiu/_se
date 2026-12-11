/* ==========================================================================
   SHOWCASE CONSOLE APP — 115-1 現代軟體工程年度技術報告（精簡上台版 v2）
   1. 單排橫向縮圖預覽列（Thumbnail Dock）取代多排折行按鈕
   2. 預設維持「精簡上台舞台」（左 3 重點＋口語提詞，右大圖/互動面板），
      長篇 README 規格與架構表收納於「展開完整技術細節」抽屜中，上台零壓力
   3. 修正圖片載入狀態切換，並保留全部 21 條驗證相對路徑
   ========================================================================== */

(() => {
  'use strict';

  const S = window.SHOWCASE;
  const D = window.SHOWCASE_DATA;
  const PROJECTS = (D && D.projects) ? D.projects : [];

  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));

  const githubMark = (cls) =>
    `<svg viewBox="0 0 24 24" fill="currentColor" class="${cls}" aria-hidden="true"><path d="M12 .297c-6.63 0-12 5.373-12 12 0 5.303 3.438 9.8 8.205 11.385.6.113.82-.258.82-.577 0-.285-.01-1.04-.015-2.04-3.338.724-4.042-1.61-4.042-1.61C4.422 18.07 3.633 17.7 3.633 17.7c-1.087-.744.084-.729.084-.729 1.205.084 1.838 1.236 1.838 1.236 1.07 1.835 2.809 1.305 3.495.998.108-.776.417-1.305.76-1.605-2.665-.3-5.466-1.332-5.466-5.93 0-1.31.465-2.38 1.235-3.22-.135-.303-.54-1.523.105-3.176 0 0 1.005-.322 3.3 1.23.96-.267 1.98-.399 3-.405 1.02.006 2.04.138 3 .405 2.28-1.552 3.285-1.23 3.285-1.23.645 1.653.24 2.873.12 3.176.765.84 1.23 1.91 1.23 3.22 0 4.61-2.805 5.625-5.475 5.92.42.36.81 1.096.81 2.22 0 1.606-.015 2.896-.015 3.286 0 .315.21.69.825.57C20.565 22.092 24 17.592 24 12.297c0-6.627-5.373-12-12-12"/></svg>`;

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

  /* ================= TOAST & CLIPBOARD ================= */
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
    } catch (_) {
      toast('複製失敗，請手動選取');
    }
  };

  /* ================= HERO (MISSION CONTROL) ================= */
  function renderHero() {
    const signals = $('#hero-signals');
    if (signals && S && S.hero) {
      const dotColor = (tone) => {
        if (tone === 'emerald') return 'bg-emerald-500';
        if (tone === 'amber') return 'bg-amber-500';
        if (tone === 'indigo') return 'bg-indigo-500';
        if (tone === 'rose') return 'bg-rose-500';
        return 'bg-blue-500';
      };

      signals.innerHTML = S.hero.signals.map((item) => `
        <button type="button" data-jump-module="${esc(item.target || '')}"
                class="w-full flex items-center justify-between gap-4 rounded-xl border border-slate-200/80 bg-white px-3.5 py-2 hover:border-blue-300 hover:bg-blue-50/40 transition text-left group">
          <span class="flex items-center gap-2.5">
            <span class="w-1.5 h-1.5 rounded-full ${dotColor(item.tone)}"></span>
            <span class="font-mono text-[10px] tracking-[0.16em] text-slate-500 group-hover:text-ink transition">${esc(item.label)}</span>
          </span>
          <span class="inline-flex items-center gap-1.5 font-mono text-[10px] font-semibold text-slate-800">
            ${esc(item.value)}
            <span class="text-slate-300 group-hover:text-accent transition">↗</span>
          </span>
        </button>
      `).join('');

      signals.addEventListener('click', (event) => {
        const btn = event.target.closest('[data-jump-module]');
        if (!btn) return;
        const idx = PROJECTS.findIndex((p) => p.id === btn.dataset.jumpModule);
        if (idx >= 0) selectModule(idx, { updateHash: true, scrollToConsole: true, centerDock: true });
      });
    }

    const bars = $('#hero-bars');
    if (bars && S && S.hero) {
      bars.innerHTML = S.hero.bars.map((value, index) => `
        <div class="flex-1 rounded-t-[3px] ${index === S.hero.bars.length - 1 ? 'bg-accent' : 'bg-blue-200/80'}"
             style="height:${value}%"></div>
      `).join('');
    }
    refreshIcons();
  }

  /* ================= HORIZONTAL THUMBNAIL DOCK (STYLE 3) ================= */
  let activeIndex = 0;

  /* ================= PLAY / PRESENTATION MODE ================= */
  const AUTOPLAY_DURATION_MS = 8000;
  let playMode = false;
  let autoPlay = false;
  let autoPlayElapsed = 0;
  let autoPlayLastTick = 0;
  let autoPlayRafId = null;
  let visualHovered = false;
  let lastAutoPlayUiKey = '';

  function isAutoPlayPaused() {
    if (lightboxState.open) return true;
    if (visualHovered) return true;
    if ($('#stage-visual-host iframe')) return true;
    return false;
  }

  function stopAutoPlayLoop() {
    if (autoPlayRafId !== null) {
      cancelAnimationFrame(autoPlayRafId);
      autoPlayRafId = null;
    }
    autoPlayLastTick = 0;
  }

  function resetAutoPlayProgress() {
    autoPlayElapsed = 0;
    autoPlayLastTick = performance.now();
    const bar = $('#autoplay-progress-bar');
    if (bar) bar.style.width = '0%';
  }

  function updateAutoPlayButtonState(pausedOverride) {
    const btn = $('#toggle-autoplay-btn');
    if (!btn) return;
    const paused = typeof pausedOverride === 'boolean' ? pausedOverride : isAutoPlayPaused();
    const uiKey = `${playMode}|${autoPlay}|${paused}`;
    if (uiKey === lastAutoPlayUiKey) return;
    lastAutoPlayUiKey = uiKey;

    let cls = 'bg-white border-slate-200 text-slate-700 hover:border-slate-300';
    let iconName = 'play-circle';
    let label = '自動輪播';

    if (autoPlay && paused) {
      cls = 'bg-amber-50 border-amber-200 text-amber-800';
      iconName = 'pause-circle';
      label = '已暫停輪播';
    } else if (autoPlay) {
      cls = 'bg-blue-600 border-blue-600 text-white shadow-sm';
      iconName = 'pause';
      label = '自動輪播中';
    }

    btn.className = `${playMode ? 'inline-flex' : 'hidden'} items-center gap-1.5 rounded-lg border px-3 py-1.5 text-[11.5px] font-semibold transition ${cls}`;
    btn.innerHTML = `${icon(iconName, 'w-3.5 h-3.5')}<span>${label}</span>`;
    refreshIcons();
  }

  function autoPlayTick(now) {
    if (!playMode || !autoPlay) {
      stopAutoPlayLoop();
      return;
    }

    if (!autoPlayLastTick) autoPlayLastTick = now;
    const dt = Math.min(now - autoPlayLastTick, 250);
    autoPlayLastTick = now;

    const paused = isAutoPlayPaused();
    updateAutoPlayButtonState(paused);

    if (!paused) {
      autoPlayElapsed += dt;
      const pct = Math.min(100, (autoPlayElapsed / AUTOPLAY_DURATION_MS) * 100);
      const bar = $('#autoplay-progress-bar');
      if (bar) bar.style.width = `${pct.toFixed(2)}%`;

      if (autoPlayElapsed >= AUTOPLAY_DURATION_MS) {
        autoPlayElapsed = 0;
        selectModule(activeIndex + 1, { updateHash: true, scrollToConsole: false, centerDock: true });
        autoPlayLastTick = performance.now();
      }
    }

    autoPlayRafId = requestAnimationFrame(autoPlayTick);
  }

  function syncPlayModeUI() {
    const enterBtn = $('#enter-play-btn');
    const exitBtn = $('#exit-play-btn');
    const track = $('#autoplay-progress-track');
    const bar = $('#autoplay-progress-bar');

    if (enterBtn) {
      enterBtn.classList.toggle('hidden', playMode);
      enterBtn.classList.toggle('inline-flex', !playMode);
    }
    if (exitBtn) {
      exitBtn.classList.toggle('hidden', !playMode);
      exitBtn.classList.toggle('inline-flex', playMode);
    }
    if (track) {
      track.classList.toggle('hidden', !(playMode && autoPlay));
    }
    if (bar && !(playMode && autoPlay)) {
      bar.style.width = '0%';
    }

    lastAutoPlayUiKey = '';
    updateAutoPlayButtonState();
  }

  function formatPlayArchRows(rows) {
    return (rows || []).map((row) => {
      const cells = (Array.isArray(row) ? row : []).map((c) => String(c ?? '').trim()).filter(Boolean);
      if (!cells.length) return '';
      const isHttpVerb = /^(GET|POST|PUT|PATCH|DELETE|HEAD|OPTIONS)$/i.test(cells[0]) && cells.length >= 2;
      const head = isHttpVerb ? `${cells[0]} ${cells[1]}` : cells[0];
      const tail = (isHttpVerb ? cells.slice(2) : cells.slice(1)).join(' · ');
      return `
        <div class="play-detail-item px-3.5 py-2.5">
          <div class="font-mono text-[14px] font-semibold text-ink leading-[1.6] break-words">${esc(head)}</div>
          ${tail ? `<p class="mt-1 text-[14px] leading-[1.75] text-slate-700">${esc(tail)}</p>` : ''}
        </div>
      `;
    }).filter(Boolean).join('');
  }

  function renderCloudflareGuideHtml(guide, isPlay = false) {
    if (!guide) return '';
    const steps = Array.isArray(guide.deploySteps) ? guide.deploySteps : [];
    const concepts = Array.isArray(guide.edgeConcepts) ? guide.edgeConcepts : [];
    if (!steps.length && !concepts.length) return '';

    const kickerCls = isPlay ? 'text-[11px]' : 'text-[10.5px]';
    const titleCls = isPlay ? 'text-[16px]' : 'text-base';
    const subCls = isPlay ? 'text-[14px] leading-[1.7]' : 'text-[13px] leading-6';
    const colHeadCls = isPlay ? 'text-[13.5px]' : 'text-[12.5px]';
    const itemTitleCls = isPlay ? 'text-[14.5px] leading-[1.55]' : 'text-[13px] leading-5';
    const itemDescCls = isPlay ? 'text-[14px] leading-[1.72]' : 'text-[12.5px] leading-6';
    const outerCls = isPlay
      ? 'mb-3.5 rounded-[6px] border border-[#C2C8CE] bg-[#E7EAED] p-4 sm:p-5'
      : 'rounded-[6px] border border-[#C2C8CE] bg-[#DCE0E4] p-5';
    const innerColCls = isPlay
      ? 'rounded-[6px] border border-[#C8CED4] bg-[#DCE0E4] p-4'
      : 'rounded-[6px] border border-[#C8CED4] bg-[#E7EAED] p-4';

    return `
      <section class="${outerCls}" aria-label="${esc(guide.title || 'Cloudflare 架設與邊緣架構')}">
        <div class="pb-3 border-b border-[#C2C8CE]">
          <div class="font-mono ${kickerCls} tracking-[0.18em] text-slate-600">${esc(guide.kicker || 'CLOUDFLARE EDGE ARCHITECTURE')}</div>
          <h4 class="mt-1 ${titleCls} font-bold text-ink flex items-center gap-2">
            ${icon('cloud', 'w-4 h-4 text-accent shrink-0')}
            <span>${esc(guide.title || 'Cloudflare 架設流程與邊緣節點原理')}</span>
          </h4>
          ${guide.subtitle ? `<p class="mt-1.5 ${subCls} text-slate-700">${esc(guide.subtitle)}</p>` : ''}
        </div>

        <div class="mt-4 grid lg:grid-cols-12 gap-4">
          ${steps.length ? `
            <div class="lg:col-span-6 ${innerColCls}">
              <div class="font-mono text-[10.5px] tracking-[0.16em] text-slate-500">DEPLOYMENT WORKFLOW</div>
              <div class="mt-0.5 ${colHeadCls} font-bold text-ink flex items-center gap-1.5">
                ${icon('terminal', 'w-3.5 h-3.5 text-accent shrink-0')}
                <span>靜態網站架設步驟</span>
              </div>
              <div class="mt-3 space-y-2.5">
                ${steps.map((s) => `
                  <div class="rounded-[6px] border border-[#C2C8CE] bg-[#D1D5D9] px-3.5 py-2.5">
                    <div class="flex items-center gap-2">
                      <span class="rounded-[6px] border border-[#1B3D58] bg-accent text-white px-1.5 py-0.5 font-mono text-[10px] font-semibold shrink-0">STEP ${esc(s.step)}</span>
                      <span class="${itemTitleCls} font-bold text-ink">${esc(s.title)}</span>
                    </div>
                    <p class="mt-1.5 ${itemDescCls} text-slate-700">${esc(s.detail)}</p>
                  </div>
                `).join('')}
              </div>
            </div>
          ` : ''}

          ${concepts.length ? `
            <div class="lg:col-span-6 ${innerColCls}">
              <div class="font-mono text-[10.5px] tracking-[0.16em] text-slate-500">EDGE ARCHITECTURE</div>
              <div class="mt-0.5 ${colHeadCls} font-bold text-ink flex items-center gap-1.5">
                ${icon('globe', 'w-3.5 h-3.5 text-accent shrink-0')}
                <span>Cloudflare 邊緣節點與運作原理</span>
              </div>
              <div class="mt-3 space-y-2.5">
                ${concepts.map((c) => `
                  <div class="rounded-[6px] border border-[#C2C8CE] bg-[#D1D5D9] px-3.5 py-2.5">
                    <div class="flex flex-wrap items-center gap-2">
                      <span class="rounded-[6px] border border-[#AEB6BF] bg-[#E7EAED] text-slate-700 px-1.5 py-0.5 font-mono text-[10px] font-semibold shrink-0">${esc(c.label)}</span>
                      <span class="${itemTitleCls} font-bold text-ink">${esc(c.title)}</span>
                    </div>
                    <p class="mt-1.5 ${itemDescCls} text-slate-700">${esc(c.detail)}</p>
                  </div>
                `).join('')}
              </div>
            </div>
          ` : ''}
        </div>
      </section>
    `;
  }

  function buildPlayDetailHtml(proj) {
    if (!proj) return '';
    const cards = [];

    const overviewItems = (proj.overviewParagraphs || [])
      .map((p) => String(p ?? '').trim())
      .filter(Boolean);

    if (overviewItems.length) {
      cards.push(`
        <div class="play-detail-card p-4 sm:p-5 flex flex-col min-w-0">
          <div class="flex items-center justify-between gap-2 pb-2.5 border-b border-[#C8CED4]">
            <div>
              <div class="font-mono text-[11px] tracking-[0.16em] text-slate-500">BACKGROUND & GOAL</div>
              <h4 class="mt-1 text-[15.5px] font-bold text-ink flex items-center gap-1.5">
                ${icon('file-text', 'w-4 h-4 text-accent shrink-0')}
                <span>專案背景與設計目標</span>
              </h4>
            </div>
          </div>
          <div class="mt-3 space-y-3 text-[15px] leading-[1.75] text-slate-700 max-h-[300px] overflow-y-auto light-scroll pr-1.5">
            ${overviewItems.map((p) => `<p>${esc(p)}</p>`).join('')}
          </div>
        </div>
      `);
    }

    const highlightItems = (proj.highlights || []).filter(
      (hl) => hl && (String(hl.title ?? '').trim() || String(hl.detail ?? '').trim())
    );

    if (highlightItems.length) {
      cards.push(`
        <div class="play-detail-card p-4 sm:p-5 flex flex-col min-w-0">
          <div class="flex items-center justify-between gap-2 pb-2.5 border-b border-[#C8CED4]">
            <div>
              <div class="font-mono text-[11px] tracking-[0.16em] text-slate-500">ENGINEERING HIGHLIGHTS</div>
              <h4 class="mt-1 text-[15.5px] font-bold text-ink flex items-center gap-1.5">
                ${icon('shield-check', 'w-4 h-4 text-accent shrink-0')}
                <span>工程亮點與防呆設計</span>
              </h4>
            </div>
          </div>
          <div class="mt-3 space-y-2.5 max-h-[300px] overflow-y-auto light-scroll pr-1.5">
            ${highlightItems.map((hl) => {
              const titleText = String(hl.title ?? '').trim();
              const detailText = String(hl.detail ?? '').trim();
              return `
                <div class="play-detail-item px-3.5 py-2.5">
                  ${titleText ? `
                    <div class="text-[14.5px] font-bold text-ink leading-[1.6] flex items-center gap-2">
                      <span class="w-1.5 h-1.5 rounded-full bg-accent shrink-0"></span>
                      <span>${esc(titleText)}</span>
                    </div>
                  ` : ''}
                  ${detailText ? `<p class="mt-1 text-[14px] leading-[1.75] text-slate-700">${esc(detailText)}</p>` : ''}
                </div>
              `;
            }).join('')}
          </div>
        </div>
      `);
    }

    const arch = proj.architectureSection;
    if (arch) {
      const archDesc = String(arch.description ?? '').trim();
      const archTitle = String(arch.title ?? '').trim();
      let rowsHtml = '';

      if (arch.kind === 'dual-tables') {
        const primaryHtml = formatPlayArchRows(arch.primaryRows);
        const secondaryHtml = formatPlayArchRows(arch.secondaryRows);
        const primaryTitle = String(arch.primaryTitle ?? '').trim();
        const secondaryTitle = String(arch.secondaryTitle ?? '').trim();
        const parts = [];
        if (primaryHtml) {
          parts.push(`
            ${primaryTitle ? `<div class="font-mono text-[12.5px] font-semibold text-slate-600 mb-2">${esc(primaryTitle)}</div>` : ''}
            <div class="space-y-2">${primaryHtml}</div>
          `);
        }
        if (secondaryHtml) {
          parts.push(`
            ${secondaryTitle ? `<div class="font-mono text-[12.5px] font-semibold text-slate-600 mt-3 mb-2">${esc(secondaryTitle)}</div>` : ''}
            <div class="space-y-2">${secondaryHtml}</div>
          `);
        }
        rowsHtml = parts.join('');
      } else {
        const singleHtml = formatPlayArchRows(arch.rows);
        if (singleHtml) rowsHtml = `<div class="space-y-2">${singleHtml}</div>`;
      }

      if (archDesc || rowsHtml) {
        cards.push(`
          <div class="play-detail-card p-4 sm:p-5 flex flex-col min-w-0">
            <div class="flex items-center justify-between gap-2 pb-2.5 border-b border-[#C8CED4]">
              <div>
                <div class="font-mono text-[11px] tracking-[0.16em] text-slate-500">ARCHITECTURE & MODULES</div>
                <h4 class="mt-1 text-[15.5px] font-bold text-ink flex items-center gap-1.5">
                  ${icon('layers', 'w-4 h-4 text-accent shrink-0')}
                  <span>${esc(archTitle || '核心模組與功能職責')}</span>
                </h4>
              </div>
            </div>
            <div class="mt-3 space-y-2.5 max-h-[300px] overflow-y-auto light-scroll pr-1.5">
              ${archDesc ? `<p class="text-[14.5px] leading-[1.75] text-slate-700">${esc(archDesc)}</p>` : ''}
              ${rowsHtml}
            </div>
          </div>
        `);
      }
    }

    const cfGuideHtml = renderCloudflareGuideHtml(proj.cloudflareGuide, true);
    if (!cfGuideHtml && !cards.length) return '';

    const gridCols = cards.length === 3
      ? 'lg:grid-cols-3'
      : cards.length === 2
        ? 'lg:grid-cols-2'
        : 'grid-cols-1';

    return `${cfGuideHtml}${cards.length ? `<div class="grid ${gridCols} gap-3">${cards.join('')}</div>` : ''}`;
  }

  function clearPlayDetailPanel() {
    const panel = $('#play-detail-panel');
    if (!panel) return;
    panel.innerHTML = '';
    panel.classList.add('hidden');
  }

  function renderPlayDetailPanel(proj) {
    const panel = $('#play-detail-panel');
    if (!panel) return;
    if (!playMode || !proj) {
      clearPlayDetailPanel();
      return;
    }

    const html = buildPlayDetailHtml(proj);
    if (!html) {
      clearPlayDetailPanel();
      return;
    }

    panel.innerHTML = html;
    panel.classList.remove('hidden');
    $$('.light-scroll', panel).forEach((el) => { el.scrollTop = 0; });
    refreshIcons();
  }

  function enterPlayMode() {
    if (playMode) return;
    playMode = true;
    document.body.classList.add('play-mode');
    syncPlayModeUI();
    renderPlayDetailPanel(PROJECTS[activeIndex]);

    const primaryWrap = $('.stage-primary-wrap');
    if (primaryWrap) primaryWrap.scrollTop = 0;

    if (document.activeElement && typeof document.activeElement.blur === 'function') {
      document.activeElement.blur();
    }

    try {
      const req = document.documentElement.requestFullscreen;
      if (typeof req === 'function' && !document.fullscreenElement) {
        const res = req.call(document.documentElement);
        if (res && typeof res.catch === 'function') res.catch(() => {});
      }
    } catch (_) {}
  }

  function exitPlayMode() {
    if (!playMode) return;
    playMode = false;
    autoPlay = false;
    stopAutoPlayLoop();
    autoPlayElapsed = 0;
    visualHovered = false;
    clearPlayDetailPanel();
    document.body.classList.remove('play-mode');
    syncPlayModeUI();

    try {
      if (document.fullscreenElement && typeof document.exitFullscreen === 'function') {
        const res = document.exitFullscreen();
        if (res && typeof res.catch === 'function') res.catch(() => {});
      }
    } catch (_) {}
  }

  function toggleAutoPlay() {
    if (!playMode) return;
    autoPlay = !autoPlay;
    if (autoPlay) {
      resetAutoPlayProgress();
      syncPlayModeUI();
      if (autoPlayRafId === null) {
        autoPlayRafId = requestAnimationFrame(autoPlayTick);
      }
    } else {
      stopAutoPlayLoop();
      autoPlayElapsed = 0;
      syncPlayModeUI();
    }
  }

  const dockSnippets = {
    hw1: '$ python my_curl.py',
    hw4: '$ gh pr merge 1',
    hw6: '6-IN-1 DOCKER SANDBOX',
    hw8: '$ pip install pyvision-bot',
    hw9: 'STEP 1 → 5 AGENT LOOP',
    hw10: '0 ERROR · ZERO SORRYAX',
    deepshield: 'TRUST = 100 - FAKE_PROB'
  };

  function renderDockCardPreview(proj, isActive) {
    const codeLabel = proj.id === 'deepshield' ? 'FLAGSHIP' : proj.code;
    const badgeCls = isActive ? 'bg-blue-600 text-white' : 'bg-slate-950/75 text-white';

    if (proj.coverSrc) {
      return `
        <div class="relative aspect-video rounded-xl overflow-hidden bg-slate-900 border border-slate-200/60">
          <img src="${esc(proj.coverSrc)}" alt="${esc(proj.shortName)}" class="w-full h-full object-cover object-top" loading="lazy" />
          <span class="absolute top-1.5 left-1.5 rounded-md ${badgeCls} backdrop-blur px-1.5 py-0.5 font-mono text-[9px] font-semibold">${esc(codeLabel)}</span>
        </div>
      `;
    }

    const isFlagship = proj.id === 'deepshield';
    const bgCls = isFlagship
      ? 'bg-gradient-to-br from-slate-900 via-slate-950 to-blue-950'
      : 'bg-slate-950';

    return `
      <div class="relative aspect-video rounded-xl overflow-hidden ${bgCls} p-2.5 flex flex-col justify-between">
        <div class="flex items-center justify-between">
          <span class="rounded ${isActive ? 'bg-blue-600 text-white' : 'bg-white/10 text-slate-300'} px-1.5 py-0.5 font-mono text-[9px] font-semibold">${esc(codeLabel)}</span>
          <span class="w-1.5 h-1.5 rounded-full ${isFlagship ? 'bg-blue-400' : 'bg-emerald-400'}"></span>
        </div>
        <div class="font-mono text-[9.5px] ${isFlagship ? 'text-blue-200' : 'text-emerald-300'} truncate">
          ${esc(dockSnippets[proj.id] || proj.categoryTag)}
        </div>
      </div>
    `;
  }

  function renderDock(centerActive = false) {
    const dock = $('#module-dock');
    if (!dock) return;

    dock.innerHTML = PROJECTS.map((proj, index) => {
      const isActive = index === activeIndex;
      return `
        <button type="button" role="tab" aria-selected="${isActive}" data-dock-idx="${index}"
                class="dock-card ${isActive ? 'active' : 'bg-white/90 border-slate-200/90'} snap-start shrink-0 w-44 sm:w-48 rounded-2xl border p-2 text-left">
          ${renderDockCardPreview(proj, isActive)}
          <div class="mt-2 px-1">
            <div class="text-[12.5px] font-bold text-ink truncate">${esc(proj.shortName)}</div>
            <div class="font-mono text-[9.5px] text-slate-400 truncate mt-0.5">${esc(proj.stageTag || proj.categoryTag)}</div>
          </div>
        </button>
      `;
    }).join('');

    if (centerActive) {
      const activeCard = dock.querySelector('[data-dock-idx="' + activeIndex + '"]');
      if (activeCard) {
        activeCard.scrollIntoView({ behavior: 'smooth', inline: 'center', block: 'nearest' });
      }
    }
  }

  function bindDock() {
    const dock = $('#module-dock');
    if (!dock) return;

    dock.addEventListener('click', (event) => {
      const card = event.target.closest('[data-dock-idx]');
      if (!card) return;
      const next = Number(card.dataset.dockIdx);
      if (Number.isNaN(next) || next === activeIndex) return;
      selectModule(next, { updateHash: true, scrollToConsole: false, centerDock: true });
    });

    $('#dock-scroll-left')?.addEventListener('click', () => {
      dock.scrollBy({ left: -420, behavior: 'smooth' });
    });
    $('#dock-scroll-right')?.addEventListener('click', () => {
      dock.scrollBy({ left: 420, behavior: 'smooth' });
    });
  }

  function selectModule(index, options = {}) {
    if (!PROJECTS.length) return;
    activeIndex = ((index % PROJECTS.length) + PROJECTS.length) % PROJECTS.length;

    const proj = PROJECTS[activeIndex];
    if (playMode && autoPlay) {
      resetAutoPlayProgress();
    }
    renderDock(Boolean(options.centerDock));
    renderStage(proj, activeIndex);
    renderStageNav(activeIndex);

    if (options.updateHash && proj) {
      try {
        history.replaceState(null, '', `#${proj.id}`);
      } catch (_) {
        window.location.hash = proj.id;
      }
    }

    if (options.scrollToConsole && !playMode) {
      const consoleSec = $('#console');
      if (consoleSec) consoleSec.scrollIntoView({ behavior: 'smooth', block: 'start' });
    }
  }

  function renderProjectLinksHtml(proj) {
    if (!proj) return '';
    const normalizeUrl = (u) => String(u ?? '').trim().replace(/\/+$/, '');
    const isValidHttpUrl = (u) => /^https?:\/\//i.test(String(u ?? '').trim());

    const seen = new Set();
    if (isValidHttpUrl(proj.githubDirUrl)) seen.add(normalizeUrl(proj.githubDirUrl));
    if (isValidHttpUrl(proj.githubReadmeUrl)) seen.add(normalizeUrl(proj.githubReadmeUrl));

    const extraLinks = [];
    const pushLink = (item) => {
      if (!item || !isValidHttpUrl(item.url)) return;
      const url = String(item.url).trim();
      const key = normalizeUrl(url);
      if (seen.has(key)) return;
      seen.add(key);
      const label = String(item.label ?? '').trim();
      if (!label) return;
      extraLinks.push({ label, url, kind: item.kind || 'live' });
    };

    if (Array.isArray(proj.links)) {
      proj.links.forEach(pushLink);
    }

    const fallbackDeploy = proj.deployUrl || proj.liveUrl;
    if (isValidHttpUrl(fallbackDeploy)) {
      const isCloudflare = /workers\.dev|pages\.dev|cloudflare/i.test(fallbackDeploy);
      pushLink({
        label: isCloudflare ? 'Cloudflare 線上展示 ↗' : (proj.id === 'hw8' ? 'PyPI 套件 ↗' : '線上展示 ↗'),
        url: fallbackDeploy,
        kind: isCloudflare ? 'cloudflare' : 'live'
      });
    }

    const renderExtraBtn = (link) => {
      if (link.kind === 'cloudflare' || link.kind === 'live' || link.kind === 'github-pages') {
        const ic = link.kind === 'cloudflare' ? 'cloud' : (link.kind === 'github-pages' ? 'globe' : 'external-link');
        return `
          <a href="${esc(link.url)}" target="_blank" rel="noopener noreferrer"
             class="inline-flex items-center gap-1.5 rounded-[6px] border border-[#1B3D58] bg-accent text-white px-3 py-1.5 text-xs font-semibold hover:bg-[#1B3D58] transition">
            ${icon(ic, 'w-3.5 h-3.5')} ${esc(link.label)}
          </a>
        `;
      }
      if (link.kind === 'github') {
        return `
          <a href="${esc(link.url)}" target="_blank" rel="noopener noreferrer"
             class="inline-flex items-center gap-1.5 rounded-[6px] border border-[#C2C8CE] bg-[#E7EAED] text-ink px-3 py-1.5 text-xs font-semibold hover:bg-[#D1D5D9] transition">
            ${icon('github', 'w-3.5 h-3.5')} ${esc(link.label)}
          </a>
        `;
      }
      return `
        <a href="${esc(link.url)}" target="_blank" rel="noopener noreferrer"
           class="inline-flex items-center gap-1.5 rounded-[6px] border border-[#C2C8CE] bg-[#DCE0E4] text-ink px-3 py-1.5 text-xs font-semibold hover:bg-[#D1D5D9] transition">
          ${icon('globe', 'w-3.5 h-3.5')} ${esc(link.label)}
        </a>
      `;
    };

    const parts = [
      ...extraLinks.map(renderExtraBtn)
    ];

    if (isValidHttpUrl(proj.githubDirUrl)) {
      parts.push(`
        <a href="${esc(proj.githubDirUrl)}" target="_blank" rel="noopener noreferrer"
           class="inline-flex items-center gap-1.5 rounded-[6px] border border-[#11161C] bg-ink text-white px-3 py-1.5 text-xs font-semibold hover:bg-slate-800 transition">
          ${icon('github', 'w-3.5 h-3.5')} 原始碼
        </a>
      `);
    }

    if (isValidHttpUrl(proj.githubReadmeUrl)) {
      parts.push(`
        <a href="${esc(proj.githubReadmeUrl)}" target="_blank" rel="noopener noreferrer"
           class="inline-flex items-center gap-1.5 rounded-[6px] border border-[#C2C8CE] bg-[#E7EAED] text-slate-800 px-3 py-1.5 text-xs font-semibold hover:bg-[#D1D5D9] transition">
          ${icon('book-open', 'w-3.5 h-3.5')} README
        </a>
      `);
    }

    return parts.join('');
  }

  /* ================= CLEAN STAGE + COLLAPSIBLE README DRAWER ================= */
  function renderStage(proj, index) {
    const host = $('#console-stage');
    if (!host || !proj) return;

    const moduleNo = String(index + 1).padStart(2, '0');
    const totalNo = String(PROJECTS.length).padStart(2, '0');
    const badgeCode = proj.id === 'deepshield' ? 'MIDTERM FLAGSHIP' : proj.code;

    host.innerHTML = `
      <article class="stage-enter rounded-3xl border border-slate-200/90 bg-white shadow-soft overflow-hidden">
        <!-- Top Bar -->
        <div class="relative shrink-0 flex flex-wrap items-center justify-between gap-3 px-5 sm:px-7 py-3 border-b border-slate-200/80 bg-slate-50/70">
          <div class="flex items-center gap-3 min-w-0">
            <div class="flex items-center gap-1.5 shrink-0">
              <span class="w-2.5 h-2.5 rounded-full bg-rose-400"></span>
              <span class="w-2.5 h-2.5 rounded-full bg-amber-400"></span>
              <span class="w-2.5 h-2.5 rounded-full bg-emerald-400"></span>
            </div>
            <span class="font-mono text-[10.5px] tracking-[0.16em] text-slate-500 truncate">
              PROJECT ${moduleNo} / ${totalNo} · ${esc(badgeCode)}
            </span>
          </div>

          <div class="flex items-center gap-2">
            <button type="button" id="enter-play-btn"
                    class="${playMode ? 'hidden' : 'inline-flex'} items-center gap-1.5 rounded-lg bg-ink hover:bg-slate-800 text-white px-3 py-1.5 text-[11.5px] font-semibold shadow-sm transition"
                    title="進入播放模式（快捷鍵 P）">
              ${icon('play', 'w-3.5 h-3.5 fill-current')}
              <span>播放模式</span>
            </button>
            <button type="button" id="toggle-autoplay-btn"
                    class="${playMode ? 'inline-flex' : 'hidden'} items-center gap-1.5 rounded-lg border px-3 py-1.5 text-[11.5px] font-semibold transition bg-white border-slate-200 text-slate-700 hover:border-slate-300"
                    title="切換自動輪播（快捷鍵 Space）">
              ${icon('play-circle', 'w-3.5 h-3.5')}
              <span>自動輪播</span>
            </button>
            <button type="button" data-stage-step="-1" class="w-8 h-8 rounded-lg border border-slate-200 bg-white hover:border-slate-300 text-slate-600 grid place-items-center transition" aria-label="上一個專案">
              ${icon('chevron-left', 'w-4 h-4')}
            </button>
            <button type="button" data-stage-step="1" class="w-8 h-8 rounded-lg border border-slate-200 bg-white hover:border-slate-300 text-slate-600 grid place-items-center transition" aria-label="下一個專案">
              ${icon('chevron-right', 'w-4 h-4')}
            </button>
            <button type="button" id="exit-play-btn"
                    class="${playMode ? 'inline-flex' : 'hidden'} items-center gap-1.5 rounded-lg bg-ink hover:bg-slate-800 text-white px-3 py-1.5 text-[11.5px] font-semibold transition"
                    title="退出播放模式（快捷鍵 Esc）">
              ${icon('x', 'w-3.5 h-3.5')}
              <span>退出播放 <span class="font-mono text-[10px] text-slate-400">(Esc)</span></span>
            </button>
          </div>

          <div id="autoplay-progress-track" class="${playMode && autoPlay ? '' : 'hidden'} absolute left-0 right-0 bottom-0 h-[2px] bg-slate-200/70 overflow-hidden pointer-events-none">
            <div id="autoplay-progress-bar" class="h-full bg-accent" style="width:0%"></div>
          </div>
        </div>

        <!-- Primary Stage: Side-by-side at md (768px+) so projector & laptop never stack awkwardly -->
        <div class="stage-primary-wrap">
          <div class="stage-play-inner">
            <div class="stage-primary-grid grid md:grid-cols-12 border-b border-slate-200/80">
            <!-- Left: Crisp Presentation Points -->
            <div class="stage-left-col md:col-span-5 p-6 sm:p-7 flex flex-col justify-between border-b md:border-b-0 md:border-r border-slate-200/80">
              <div>
                <div class="flex flex-wrap items-center gap-2">
                  <span class="inline-flex items-center rounded-full bg-blue-50 border border-blue-100 text-blue-700 px-3 py-0.5 font-mono text-[10px] font-semibold tracking-[0.14em]">
                    ${esc(badgeCode)}
                  </span>
                  <span class="inline-flex items-center rounded-full bg-slate-100 text-slate-600 px-2.5 py-0.5 font-mono text-[10px]">
                    ${esc(proj.stageTag || proj.categoryTag)}
                  </span>
                </div>

                <h3 class="font-display mt-3.5 text-2xl sm:text-[1.75rem] font-black tracking-[-0.03em] leading-snug text-ink">
                  ${esc(proj.shortTitle || proj.shortName)}
                </h3>
                <p class="mt-1 font-mono text-[11px] text-slate-400 leading-5">${esc(proj.fullTitle)}</p>

                <p class="stage-oneliner mt-2.5 text-[14px] leading-6 text-slate-600">
                  ${esc(proj.oneLiner)}
                </p>

                <!-- 3 Punchy Stage Bullets -->
                ${(proj.slideBullets && proj.slideBullets.length) ? `
                  <ul class="stage-bullets mt-4 space-y-2.5 border-t border-slate-100 pt-4">
                    ${proj.slideBullets.map((b) => `
                      <li class="flex items-start gap-2.5 text-[13.5px] leading-6 text-slate-800 font-medium">
                        <span class="mt-1 inline-flex h-5 w-5 shrink-0 items-center justify-center rounded-full bg-blue-50 border border-blue-100 text-accent">
                          ${icon('check', 'w-3 h-3')}
                        </span>
                        <span>${esc(b)}</span>
                      </li>
                    `).join('')}
                  </ul>
                ` : ''}
              </div>

              <div class="mt-5 pt-4 border-t border-slate-100">
                <div class="flex flex-wrap gap-1.5 mb-4">
                  ${(proj.techTags || []).map((tag) => `
                    <span class="rounded-md bg-slate-50 border border-slate-200/90 px-2 py-0.5 font-mono text-[10px] text-slate-600">${esc(tag)}</span>
                  `).join('')}
                </div>

                <div class="flex flex-wrap gap-2">
                  ${renderProjectLinksHtml(proj)}
                </div>
              </div>
            </div>

            <!-- Right: Big Visual / Interactive Focus -->
            <div class="stage-visual-col md:col-span-7 p-5 sm:p-7 bg-slate-50/55 flex flex-col justify-center">
              <div id="stage-visual-host"></div>
            </div>
            </div>

            <!-- Play Mode Bottom Detail Panel (Synced dynamically on project switch; cleared when exiting) -->
            <section id="play-detail-panel" class="play-detail-panel hidden" aria-label="播放模式專案重點說明"></section>
          </div>
        </div>

        <!-- Lower Technical Whitepaper (Always Expanded in Normal Mode; Hidden in Play Mode) -->
        <div class="stage-whitepaper p-6 sm:p-7 space-y-6 bg-white">
          ${renderCloudflareGuideHtml(proj.cloudflareGuide, false)}
          <div class="grid lg:grid-cols-12 gap-6">
            <div class="lg:col-span-6 rounded-2xl border border-slate-200/80 bg-slate-50/50 p-5">
              <div class="kicker">BACKGROUND & GOAL</div>
              <h4 class="mt-2 text-base font-bold text-ink flex items-center gap-2">
                ${icon('file-text', 'w-4 h-4 text-accent')}
                <span>專案背景與設計目標</span>
              </h4>
              <div class="mt-3 space-y-3 text-[13.5px] leading-7 text-slate-600">
                ${(proj.overviewParagraphs || []).map((p) => `<p>${esc(p)}</p>`).join('')}
              </div>
            </div>

            <div class="lg:col-span-6 rounded-2xl border border-slate-200/80 bg-slate-50/50 p-5">
              <div class="kicker">ENGINEERING HIGHLIGHTS</div>
              <h4 class="mt-2 text-base font-bold text-ink flex items-center gap-2">
                ${icon('shield-check', 'w-4 h-4 text-accent')}
                <span>工程亮點與防呆設計</span>
              </h4>
              <div class="mt-3 space-y-3">
                ${(proj.highlights || []).map((hl) => `
                  <div class="rounded-xl border border-slate-200/80 bg-white p-3.5">
                    <div class="text-[13px] font-bold text-ink flex items-center gap-2">
                      <span class="w-1.5 h-1.5 rounded-full bg-accent shrink-0"></span>
                      <span>${esc(hl.title)}</span>
                    </div>
                    <p class="mt-1 text-[12.5px] leading-6 text-slate-600">${esc(hl.detail)}</p>
                  </div>
                `).join('')}
              </div>
            </div>
          </div>

          ${renderArchitectureHtml(proj.architectureSection)}
          ${renderQuickStartHtml(proj.quickStart)}
        </div>

        <!-- Play Mode Minimal Bottom Progress Pill Bar -->
        <div id="play-dock-footer" class="play-dock-footer hidden shrink-0 items-center justify-between gap-4 px-5 sm:px-7 py-3 border-t border-slate-200/80 bg-slate-50/90">
          <div class="flex items-center gap-1.5 overflow-x-auto light-scroll py-0.5">
            ${PROJECTS.map((p, idx) => {
              const pillLabel = p.id === 'deepshield' ? 'DeepShield' : p.code;
              const isAct = idx === index;
              return `
                <button type="button" data-play-jump="${idx}"
                        class="shrink-0 rounded-full px-3 py-1 font-mono text-[11px] font-semibold transition ${isAct ? 'bg-ink text-white shadow-sm' : 'bg-white border border-slate-200/90 text-slate-500 hover:border-slate-300 hover:text-ink'}"
                        aria-current="${isAct ? 'page' : 'false'}">
                  ${esc(pillLabel)}
                </button>
              `;
            }).join('')}
          </div>
          <div class="hidden lg:flex items-center gap-3 font-mono text-[10px] text-slate-400 shrink-0">
            <span>← / → 切換</span>
            <span>·</span>
            <span>Space 輪播</span>
            <span>·</span>
            <span>Esc 退出</span>
          </div>
        </div>
      </article>
    `;

    $('#enter-play-btn', host)?.addEventListener('click', enterPlayMode);
    $('#exit-play-btn', host)?.addEventListener('click', exitPlayMode);
    $('#toggle-autoplay-btn', host)?.addEventListener('click', toggleAutoPlay);

    $$('[data-play-jump]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        const next = Number(btn.dataset.playJump);
        if (!Number.isNaN(next) && next !== activeIndex) {
          selectModule(next, { updateHash: true, scrollToConsole: false, centerDock: true });
        }
      });
    });

    const visualCol = $('.stage-visual-col', host);
    if (visualCol) {
      visualHovered = visualCol.matches(':hover');
      visualCol.addEventListener('mouseenter', () => {
        visualHovered = true;
        if (playMode && autoPlay) updateAutoPlayButtonState(true);
      });
      visualCol.addEventListener('mouseleave', () => {
        visualHovered = false;
        if (playMode && autoPlay) updateAutoPlayButtonState();
      });
    } else {
      visualHovered = false;
    }

    $$('[data-stage-step]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        selectModule(activeIndex + Number(btn.dataset.stageStep), { updateHash: true, scrollToConsole: false, centerDock: true });
      });
    });

    $$('[data-copy-qs]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        const idx = Number(btn.dataset.copyQs);
        const block = proj.quickStart && proj.quickStart.blocks && proj.quickStart.blocks[idx];
        if (block) copyText(block.code);
      });
    });

    mountVisualPanel($('#stage-visual-host', host), proj);
    syncPlayModeUI();
    renderPlayDetailPanel(proj);
    if (playMode) {
      const primaryWrap = $('.stage-primary-wrap', host);
      if (primaryWrap) primaryWrap.scrollTop = 0;
    }
    refreshIcons();
  }

  function renderTableHtml(columns, rows) {
    return `
      <div class="overflow-x-auto light-scroll rounded-xl border border-slate-200/90 bg-white">
        <table class="w-full text-left border-collapse text-[12.5px]">
          <thead>
            <tr class="bg-slate-50 border-b border-slate-200/80">
              ${(columns || []).map((col) => `
                <th class="px-4 py-3 font-mono text-[10.5px] font-semibold tracking-wider text-slate-500 whitespace-nowrap">${esc(col)}</th>
              `).join('')}
            </tr>
          </thead>
          <tbody class="divide-y divide-slate-100">
            ${(rows || []).map((row) => `
              <tr class="hover:bg-slate-50/70 transition">
                ${row.map((cell, ci) => `
                  <td class="px-4 py-3 leading-6 ${ci === 0 ? 'font-mono text-[11.5px] font-semibold text-ink whitespace-nowrap' : 'text-slate-600'}">${esc(cell)}</td>
                `).join('')}
              </tr>
            `).join('')}
          </tbody>
        </table>
      </div>
    `;
  }

  function renderArchitectureHtml(arch) {
    if (!arch) return '';
    if (arch.kind === 'dual-tables') {
      return `
        <div class="rounded-2xl border border-slate-200/80 bg-slate-50/50 p-5">
          <div class="kicker">ARCHITECTURE & SPECIFICATIONS</div>
          <h4 class="mt-2 text-base font-bold text-ink">${esc(arch.title)}</h4>
          <p class="mt-1 text-[13px] text-slate-600 leading-6">${esc(arch.description)}</p>
          <div class="mt-4 grid xl:grid-cols-12 gap-5">
            <div class="xl:col-span-7">
              <div class="mb-2 text-[12px] font-bold text-slate-700">${esc(arch.primaryTitle)}</div>
              ${renderTableHtml(arch.primaryColumns, arch.primaryRows)}
            </div>
            <div class="xl:col-span-5">
              <div class="mb-2 text-[12px] font-bold text-slate-700">${esc(arch.secondaryTitle)}</div>
              ${renderTableHtml(arch.secondaryColumns, arch.secondaryRows)}
            </div>
          </div>
        </div>
      `;
    }
    return `
      <div class="rounded-2xl border border-slate-200/80 bg-slate-50/50 p-5">
        <div class="kicker">ARCHITECTURE & SPECIFICATIONS</div>
        <h4 class="mt-2 text-base font-bold text-ink">${esc(arch.title)}</h4>
        <p class="mt-1 text-[13px] text-slate-600 leading-6">${esc(arch.description)}</p>
        <div class="mt-4">${renderTableHtml(arch.columns, arch.rows)}</div>
      </div>
    `;
  }

  function renderQuickStartHtml(qs) {
    if (!qs || !qs.blocks || !qs.blocks.length) return '';
    const cols = qs.blocks.length > 1 ? 'lg:grid-cols-2' : 'grid-cols-1';
    return `
      <div class="rounded-2xl border border-slate-200/80 bg-slate-50/50 p-5">
        <div class="flex flex-col sm:flex-row sm:items-center sm:justify-between gap-2">
          <div>
            <div class="kicker">QUICK START</div>
            <h4 class="mt-1 text-base font-bold text-ink">快速啟動與測試指令</h4>
          </div>
          ${qs.note ? `<p class="text-[12px] text-slate-500 max-w-xl">${esc(qs.note)}</p>` : ''}
        </div>
        <div class="mt-4 grid ${cols} gap-4">
          ${qs.blocks.map((block, i) => `
            <div class="rounded-xl bg-slate-950 border border-slate-800 overflow-hidden flex flex-col">
              <div class="flex items-center justify-between gap-3 px-4 py-2.5 bg-slate-900 border-b border-slate-800">
                <span class="font-mono text-[10.5px] text-slate-400 truncate">${esc(block.label)}</span>
                <button type="button" data-copy-qs="${i}"
                        class="inline-flex items-center gap-1.5 rounded-md bg-white/10 hover:bg-white/20 text-slate-200 px-2.5 py-1 text-[10px] font-semibold transition shrink-0">
                  ${icon('copy', 'w-3 h-3')} 複製
                </button>
              </div>
              <pre class="code-block p-4 text-slate-200 overflow-x-auto code-scroll flex-1"><code>${esc(block.code)}</code></pre>
            </div>
          `).join('')}
        </div>
      </div>
    `;
  }

  function renderStageNav(index) {
    const host = $('#stage-nav');
    if (!host || !PROJECTS.length) return;

    const prevIdx = (index - 1 + PROJECTS.length) % PROJECTS.length;
    const nextIdx = (index + 1) % PROJECTS.length;
    const prevProj = PROJECTS[prevIdx];
    const nextProj = PROJECTS[nextIdx];

    host.innerHTML = `
      <button type="button" data-nav-idx="${prevIdx}"
              class="group rounded-2xl border border-slate-200/90 bg-white px-5 py-4 text-left hover:border-blue-300 hover:shadow-soft transition flex items-center justify-between gap-4">
        <div class="min-w-0">
          <div class="font-mono text-[10px] tracking-[0.16em] text-slate-400">← PREVIOUS</div>
          <div class="mt-0.5 text-[15px] font-bold text-ink group-hover:text-accent transition truncate">
            ${esc(prevProj.id === 'deepshield' ? 'DeepShield' : prevProj.code)} · ${esc(prevProj.shortName)}
          </div>
        </div>
        <span class="w-8 h-8 rounded-xl bg-slate-50 border border-slate-200 grid place-items-center text-slate-500 group-hover:text-accent group-hover:border-blue-200 transition shrink-0">
          ${icon('arrow-left', 'w-4 h-4')}
        </span>
      </button>

      <button type="button" data-nav-idx="${nextIdx}"
              class="group rounded-2xl border border-slate-200/90 bg-white px-5 py-4 text-right hover:border-blue-300 hover:shadow-soft transition flex items-center justify-between gap-4">
        <span class="w-8 h-8 rounded-xl bg-slate-50 border border-slate-200 grid place-items-center text-slate-500 group-hover:text-accent group-hover:border-blue-200 transition shrink-0">
          ${icon('arrow-right', 'w-4 h-4')}
        </span>
        <div class="min-w-0">
          <div class="font-mono text-[10px] tracking-[0.16em] text-slate-400">NEXT →</div>
          <div class="mt-0.5 text-[15px] font-bold text-ink group-hover:text-accent transition truncate">
            ${esc(nextProj.id === 'deepshield' ? 'DeepShield' : nextProj.code)} · ${esc(nextProj.shortName)}
          </div>
        </div>
      </button>
    `;

    $$('[data-nav-idx]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        selectModule(Number(btn.dataset.navIdx), { updateHash: true, scrollToConsole: true, centerDock: true });
      });
    });
    refreshIcons();
  }

  /* ================= RIGHT-HAND VISUAL PANELS ================= */
  function mountVisualPanel(host, proj) {
    if (!host) return;
    switch (proj.visualType) {
      case 'screenshots':
        buildScreenshotCarousel(host, proj.screenshots || [], `${proj.code} / LIVE SCREENSHOTS`);
        break;
      case 'terminal':
        buildTerminalPanel(host, proj.terminalDemo);
        break;
      case 'hw5-microservices':
        buildHw5Panel(host, proj);
        break;
      case 'hw6-testpulse':
        buildHw6Panel(host, proj);
        break;
      case 'hw7-3d-edge':
        buildHw7Panel(host, proj);
        break;
      case 'hw8-pypi':
        buildHw8Panel(host, proj);
        break;
      case 'hw9-agent-steps':
        buildHw9Panel(host, proj);
        break;
      case 'hw10-lean4':
        buildHw10Panel(host, proj);
        break;
      case 'deepshield-modes':
        buildDeepShieldPanel(host, proj);
        break;
      default:
        buildTerminalPanel(host, proj.terminalDemo);
    }
  }

  /* ---------- 1. Screenshot Carousel ---------- */
  function buildScreenshotCarousel(host, shots, headerLabel = 'SCREENSHOT VIEWER') {
    if (!host || !shots.length) return;
    const gallery = shots.map((s) => ({
      src: s.src,
      title: s.title,
      caption: s.caption
    }));
    let idx = 0;

    host.innerHTML = `
      <div class="rounded-2xl border border-slate-200 bg-slate-900 overflow-hidden shadow-sm">
        <div class="flex items-center justify-between px-4 py-2.5 bg-slate-950 border-b border-slate-800">
          <div class="flex items-center gap-1.5">
            <span class="w-2.5 h-2.5 rounded-full bg-rose-400"></span>
            <span class="w-2.5 h-2.5 rounded-full bg-amber-400"></span>
            <span class="w-2.5 h-2.5 rounded-full bg-emerald-400"></span>
          </div>
          <span class="font-mono text-[9.5px] tracking-[0.16em] text-slate-400 truncate">${esc(headerLabel)}</span>
          <span class="font-mono text-[9.5px] text-slate-400" data-car-count></span>
        </div>

        <div class="relative aspect-video bg-slate-900/95 group cursor-zoom-in flex items-center justify-center p-2">
          <img data-car-img alt="" class="max-w-full max-h-full object-contain rounded-lg shadow-lg" loading="eager" />
          <div data-car-fallback class="fallback-img hidden rounded-lg">
            ${icon('image-off', 'w-7 h-7')}
            <span class="text-xs font-semibold text-slate-300">找不到截圖檔案</span>
            <span class="font-mono text-[10px] text-slate-500 px-4 text-center" data-car-badpath></span>
          </div>

          ${gallery.length > 1 ? `
            <button type="button" data-car-prev class="absolute left-3 top-1/2 -translate-y-1/2 w-9 h-9 rounded-full bg-black/60 hover:bg-black/85 text-white grid place-items-center transition opacity-90 group-hover:opacity-100" aria-label="上一張">${icon('chevron-left', 'w-5 h-5')}</button>
            <button type="button" data-car-next class="absolute right-3 top-1/2 -translate-y-1/2 w-9 h-9 rounded-full bg-black/60 hover:bg-black/85 text-white grid place-items-center transition opacity-90 group-hover:opacity-100" aria-label="下一張">${icon('chevron-right', 'w-5 h-5')}</button>
          ` : ''}

          <button type="button" data-car-zoom class="absolute bottom-3 right-3 inline-flex items-center gap-1.5 rounded-full bg-black/65 hover:bg-black/90 text-white px-3 py-1.5 text-[10.5px] font-semibold transition">
            ${icon('maximize-2', 'w-3.5 h-3.5')} 點擊放大
          </button>
        </div>
      </div>

      <div class="mt-3 flex items-start justify-between gap-4">
        <div class="min-w-0">
          <div class="text-[13.5px] font-bold text-ink" data-car-title></div>
          <p class="mt-0.5 text-[12px] leading-5 text-slate-500" data-car-caption></p>
        </div>
      </div>

      ${gallery.length > 1 ? `
        <div data-car-thumbs class="mt-2.5 flex gap-2 overflow-x-auto pb-1 light-scroll"></div>
      ` : ''}
    `;

    const img = $('[data-car-img]', host);
    const fallback = $('[data-car-fallback]', host);
    const badPath = $('[data-car-badpath]', host);
    const title = $('[data-car-title]', host);
    const caption = $('[data-car-caption]', host);
    const count = $('[data-car-count]', host);
    const thumbs = $('[data-car-thumbs]', host);

    if (thumbs) {
      thumbs.innerHTML = gallery.map((shot, i) => `
        <button type="button" data-thumb="${i}"
                class="thumb shrink-0 w-20 sm:w-24 rounded-lg overflow-hidden border-2 border-transparent bg-slate-200"
                aria-label="${esc(shot.title)}">
          <img src="${esc(shot.src)}" alt="${esc(shot.title)}" class="w-full aspect-video object-cover" loading="lazy" />
        </button>
      `).join('');

      thumbs.addEventListener('click', (event) => {
        const btn = event.target.closest('[data-thumb]');
        if (!btn) return;
        idx = Number(btn.dataset.thumb);
        paint();
      });
    }

    img.addEventListener('load', () => {
      img.classList.remove('hidden');
      fallback.classList.add('hidden');
    });

    img.addEventListener('error', () => {
      img.classList.add('hidden');
      fallback.classList.remove('hidden');
      if (badPath) badPath.textContent = gallery[idx] ? gallery[idx].src : '';
    });

    function paint() {
      const shot = gallery[idx];
      img.classList.remove('hidden');
      fallback.classList.add('hidden');
      img.src = shot.src;
      img.alt = shot.title;
      title.textContent = shot.title;
      caption.textContent = shot.caption;
      count.textContent = `${String(idx + 1).padStart(2, '0')} / ${String(gallery.length).padStart(2, '0')}`;
      if (thumbs) {
        $$('[data-thumb]', thumbs).forEach((b) => {
          b.classList.toggle('active', Number(b.dataset.thumb) === idx);
        });
      }
    }

    $('[data-car-prev]', host)?.addEventListener('click', (e) => {
      e.stopPropagation();
      idx = (idx - 1 + gallery.length) % gallery.length;
      paint();
    });
    $('[data-car-next]', host)?.addEventListener('click', (e) => {
      e.stopPropagation();
      idx = (idx + 1) % gallery.length;
      paint();
    });
    $('[data-car-zoom]', host)?.addEventListener('click', (e) => {
      e.stopPropagation();
      openLightbox(gallery, idx);
    });
    img.addEventListener('click', () => openLightbox(gallery, idx));

    paint();
    refreshIcons();
  }

  /* ---------- 2. Terminal Panel ---------- */
  function buildTerminalPanel(host, demo) {
    if (!host || !demo) return;
    const tabs = demo.tabs || [];
    let tabIdx = 0;

    host.innerHTML = `
      <div class="rounded-2xl bg-slate-950 border border-slate-800 overflow-hidden shadow-soft">
        <div class="flex flex-wrap items-center justify-between gap-2 px-4 py-3 bg-slate-900 border-b border-slate-800">
          <div class="flex items-center gap-2 min-w-0">
            <span class="w-2.5 h-2.5 rounded-full bg-rose-400"></span>
            <span class="w-2.5 h-2.5 rounded-full bg-amber-400"></span>
            <span class="w-2.5 h-2.5 rounded-full bg-emerald-400"></span>
            <span class="ml-1.5 font-mono text-[10px] text-slate-400 truncate">${esc(demo.filename || 'terminal')}</span>
          </div>
          <div class="flex items-center gap-2">
            ${demo.badge ? `<span class="rounded-full bg-emerald-500/15 border border-emerald-500/25 px-2.5 py-0.5 font-mono text-[9.5px] text-emerald-300">${esc(demo.badge)}</span>` : ''}
            <button type="button" data-term-copy class="inline-flex items-center gap-1 rounded-md bg-white/10 hover:bg-white/20 text-slate-200 px-2.5 py-1 text-[10px] font-semibold transition">
              ${icon('copy', 'w-3 h-3')} 複製
            </button>
          </div>
        </div>

        ${tabs.length > 1 ? `
          <div class="flex flex-wrap gap-1.5 px-4 pt-3 bg-slate-950 border-b border-slate-800/80 pb-3" data-term-tabs>
            ${tabs.map((t, i) => `
              <button type="button" data-term-tab="${i}"
                      class="rounded-lg px-3 py-1.5 font-mono text-[10.5px] transition ${i === 0 ? 'bg-blue-600 text-white font-semibold' : 'bg-slate-900 text-slate-400 hover:text-white border border-slate-800'}">
                ${esc(t.label)}
              </button>
            `).join('')}
          </div>
        ` : ''}

        <pre class="code-block p-5 text-slate-200 max-h-[340px] overflow-auto code-scroll"><code data-term-code></code></pre>
      </div>
      ${demo.note ? `<p class="mt-2.5 text-[11.5px] leading-5 text-slate-500">${esc(demo.note)}</p>` : ''}
    `;

    const codeEl = $('[data-term-code]', host);
    const paint = () => {
      const current = tabs[tabIdx];
      if (codeEl && current) codeEl.textContent = current.code;
      $$('[data-term-tab]', host).forEach((btn, i) => {
        btn.className = i === tabIdx
          ? 'rounded-lg px-3 py-1.5 font-mono text-[10.5px] transition bg-blue-600 text-white font-semibold'
          : 'rounded-lg px-3 py-1.5 font-mono text-[10.5px] transition bg-slate-900 text-slate-400 hover:text-white border border-slate-800';
      });
    };

    host.addEventListener('click', (e) => {
      const btn = e.target.closest('[data-term-tab]');
      if (btn) {
        tabIdx = Number(btn.dataset.termTab);
        paint();
      }
    });
    $('[data-term-copy]', host)?.addEventListener('click', () => {
      if (tabs[tabIdx]) copyText(tabs[tabIdx].code);
    });

    paint();
    refreshIcons();
  }

  /* ---------- 3. HW5 Microservices ---------- */
  function buildHw5Panel(host, proj) {
    const cfg = proj.interactiveConfig;
    const nodes = (cfg && cfg.nodes) || [];
    let view = 'arch';
    let selectedId = nodes[0] ? nodes[0].id : 'nginx';

    host.innerHTML = `
      <div class="flex flex-wrap items-center justify-between gap-2 mb-3.5">
        <div class="inline-flex p-1 rounded-xl bg-white border border-slate-200/90 shadow-sm" role="tablist">
          <button type="button" data-hw5-view="arch" aria-selected="true" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">五容器互動架構圖</button>
          <button type="button" data-hw5-view="shots" aria-selected="false" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">實機截圖（${(proj.screenshots || []).length} 張）</button>
        </div>
        <span class="font-mono text-[10px] text-slate-400">${esc(cfg.networkName || 'app-network')}</span>
      </div>
      <div data-hw5-body></div>
    `;

    const body = $('[data-hw5-body]', host);
    const byId = (id) => nodes.find((n) => n.id === id);

    const nodeCard = (n) => {
      if (!n) return '';
      const active = n.id === selectedId;
      return `
        <button type="button" data-hw5-node="${esc(n.id)}"
                class="arch-node ${active ? 'active' : ''} w-full rounded-xl p-3">
          <div class="flex items-center justify-between gap-2">
            <span class="inline-flex items-center gap-2 min-w-0">
              <span class="w-2.5 h-2.5 rounded-full shrink-0" style="background:${esc(n.color)}"></span>
              <span class="font-mono text-[11.5px] font-bold text-ink truncate">${esc(n.name)}</span>
            </span>
            <span class="font-mono text-[9.5px] rounded bg-slate-100 px-1.5 py-0.5 text-slate-600 shrink-0">${esc(n.port.split('（')[0])}</span>
          </div>
          <div class="mt-1 text-[11px] text-slate-500 truncate">${esc(n.role)}</div>
        </button>
      `;
    };

    function paintArch() {
      const activeNode = byId(selectedId) || nodes[0];
      body.innerHTML = `
        <div class="rounded-2xl border border-slate-200/90 bg-white p-4">
          <div class="flex flex-col items-center gap-2">
            <div class="w-full max-w-xs">${nodeCard(byId('nginx'))}</div>
            <div class="flex items-center gap-3 text-[10px] font-mono text-slate-400">
              <span>↙ /api/*</span>
              <span class="h-3.5 w-px bg-slate-200"></span>
              <span>/api/python/* ↘</span>
            </div>
            <div class="grid sm:grid-cols-2 gap-2.5 w-full">
              ${nodeCard(byId('node'))}
              ${nodeCard(byId('python'))}
            </div>
            <div class="h-2.5 w-px bg-slate-300"></div>
            <div class="grid sm:grid-cols-2 gap-2.5 w-full">
              ${nodeCard(byId('postgres'))}
              ${nodeCard(byId('adminer'))}
            </div>
          </div>

          ${activeNode ? `
            <div class="mt-3.5 rounded-xl bg-slate-950 text-slate-200 p-4 border border-slate-800">
              <div class="flex flex-wrap items-center justify-between gap-2">
                <div class="flex items-center gap-2">
                  <span class="w-2.5 h-2.5 rounded-full" style="background:${esc(activeNode.color)}"></span>
                  <span class="font-mono text-[12px] font-bold text-white">${esc(activeNode.name)}</span>
                  <span class="font-mono text-[10px] text-slate-400">(${esc(activeNode.image)})</span>
                </div>
                <span class="rounded-md bg-white/10 px-2 py-0.5 font-mono text-[10px] text-blue-300">${esc(activeNode.port)}</span>
              </div>
              <p class="mt-1.5 text-[12px] leading-6 text-slate-300">${esc(activeNode.description)}</p>
              <div class="mt-2 space-y-1 font-mono text-[10.5px] text-emerald-300">
                ${(activeNode.routes || []).map((r) => `<div>› ${esc(r)}</div>`).join('')}
              </div>
            </div>
          ` : ''}
        </div>
      `;

      $$('[data-hw5-node]', body).forEach((btn) => {
        btn.addEventListener('click', () => {
          selectedId = btn.dataset.hw5Node;
          paintArch();
        });
      });
      refreshIcons();
    }

    function paint() {
      $$('[data-hw5-view]', host).forEach((b) => {
        b.setAttribute('aria-selected', String(b.dataset.hw5View === view));
      });
      if (view === 'arch') paintArch();
      else buildScreenshotCarousel(body, proj.screenshots || [], 'HW5 / DOCKER MICROSERVICES');
    }

    $$('[data-hw5-view]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        view = btn.dataset.hw5View;
        paint();
      });
    });

    paint();
  }

  /* ---------- 4. HW6 TestPulse Omni ---------- */
  function buildHw6Panel(host, proj) {
    const cfg = proj.interactiveConfig;
    const modules = (cfg && cfg.modules) || [];
    const sandboxSpecs = (cfg && cfg.sandboxSpecs) || [];
    let view = 'modules';
    let modIdx = 0;

    host.innerHTML = `
      <div class="flex flex-wrap items-center justify-between gap-2 mb-3.5">
        <div class="inline-flex p-1 rounded-xl bg-white border border-slate-200/90 shadow-sm" role="tablist">
          <button type="button" data-hw6-view="modules" aria-selected="true" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">六大測試模組</button>
          <button type="button" data-hw6-view="sandbox" aria-selected="false" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">Docker 隔離沙箱</button>
        </div>
        <span class="font-mono text-[10px] text-emerald-600 bg-emerald-50 border border-emerald-100 rounded-full px-2.5 py-1">6-IN-1 ENGINE</span>
      </div>
      <div data-hw6-body></div>

      ${(proj.screenshots && proj.screenshots.length) ? `
        <div class="mt-3.5 rounded-[6px] border border-[#C2C8CE] bg-[#E7EAED] p-3.5">
          <div class="flex items-center justify-between gap-2 pb-2.5 mb-3 border-b border-[#C8CED4]">
            <span class="font-mono text-[10.5px] font-semibold tracking-[0.16em] text-slate-600">LIVE SCREENSHOTS · 實機操作截圖</span>
            <span class="font-mono text-[10px] text-slate-500">支援切換與點擊燈箱放大</span>
          </div>
          <div data-hw6-shots></div>
        </div>
      ` : ''}
    `;

    const body = $('[data-hw6-body]', host);
    const shotsHost = $('[data-hw6-shots]', host);
    if (shotsHost && proj.screenshots && proj.screenshots.length) {
      buildScreenshotCarousel(shotsHost, proj.screenshots, 'HW6 / TESTPULSE OMNI SCREENSHOTS');
    }

    function paintModules() {
      const m = modules[modIdx];
      body.innerHTML = `
        <div class="grid grid-cols-2 sm:grid-cols-3 gap-2">
          ${modules.map((item, i) => `
            <button type="button" data-hw6-mod="${i}"
                    class="step-btn ${i === modIdx ? 'active' : 'bg-white border-slate-200 text-slate-600 hover:border-slate-300'} rounded-xl border px-3 py-2 text-left">
              <div class="font-mono text-[9.5px] opacity-70">MODULE ${esc(item.num)}</div>
              <div class="mt-0.5 text-[11.5px] font-bold truncate">${esc(item.name.split('（')[0])}</div>
            </button>
          `).join('')}
        </div>

        ${m ? `
          <div class="mt-3.5 rounded-2xl border border-slate-200/90 bg-white p-4 sm:p-5">
            <div class="flex flex-wrap items-center justify-between gap-2">
              <h4 class="text-base font-bold text-ink">${esc(m.num)} · ${esc(m.name)}</h4>
              <span class="rounded-md bg-blue-50 border border-blue-100 px-2.5 py-0.5 font-mono text-[10px] font-semibold text-blue-700">${esc(m.engine)}</span>
            </div>
            <p class="mt-2 text-[12.5px] leading-6 text-slate-600">${esc(m.summary)}</p>

            <div class="mt-3 rounded-xl bg-slate-950 border border-slate-800 overflow-hidden">
              <div class="flex items-center justify-between px-3.5 py-2 bg-slate-900 border-b border-slate-800">
                <span class="font-mono text-[9.5px] text-slate-400">${esc(m.endpoint)}</span>
                <button type="button" data-copy-hw6 class="text-slate-400 hover:text-white transition" aria-label="複製範例 JSON">${icon('copy', 'w-3.5 h-3.5')}</button>
              </div>
              <pre class="code-block p-3.5 text-slate-200 overflow-x-auto code-scroll max-h-[160px]"><code>${esc(m.sampleJson)}</code></pre>
            </div>
          </div>
        ` : ''}
      `;

      $$('[data-hw6-mod]', body).forEach((btn) => {
        btn.addEventListener('click', () => {
          modIdx = Number(btn.dataset.hw6Mod);
          paintModules();
        });
      });
      $('[data-copy-hw6]', body)?.addEventListener('click', () => {
        if (m) copyText(m.sampleJson);
      });
      refreshIcons();
    }

    function paintSandbox() {
      body.innerHTML = `
        <div class="rounded-2xl bg-slate-950 text-slate-200 p-5 border border-slate-800 shadow-soft">
          <div class="flex items-center justify-between">
            <span class="font-mono text-[10px] tracking-[0.18em] text-slate-400">DOCKER SANDBOX ISOLATION</span>
            <span class="inline-flex items-center gap-1.5 rounded-full bg-emerald-500/15 border border-emerald-500/25 px-2.5 py-0.5 font-mono text-[9.5px] text-emerald-300">HARDENED</span>
          </div>
          <div class="mt-3.5 grid sm:grid-cols-2 gap-2.5">
            ${sandboxSpecs.map((spec) => `
              <div class="rounded-xl bg-white/[0.04] border border-white/10 p-3">
                <div class="font-mono text-[9.5px] text-blue-300 tracking-wider">${esc(spec.label)}</div>
                <div class="mt-1 font-mono text-[11px] text-white leading-5">${esc(spec.value)}</div>
              </div>
            `).join('')}
          </div>
        </div>
      `;
      refreshIcons();
    }

    function paint() {
      $$('[data-hw6-view]', host).forEach((b) => {
        b.setAttribute('aria-selected', String(b.dataset.hw6View === view));
      });
      if (view === 'modules') paintModules();
      else paintSandbox();
    }

    $$('[data-hw6-view]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        view = btn.dataset.hw6View;
        paint();
      });
    });

    paint();
  }

  /* ---------- 5. HW7 3D Dark Sky Map + Cloudflare Workers ---------- */
  function buildHw7Panel(host, proj) {
    const cfg = proj.interactiveConfig || {};
    let view = 'shots';

    host.innerHTML = `
      <div class="flex flex-wrap items-center justify-between gap-2 mb-3.5">
        <div class="inline-flex flex-wrap p-1 rounded-xl bg-white border border-slate-200/90 shadow-sm" role="tablist">
          <button type="button" data-hw7-view="shots" aria-selected="true" class="sub-tab-btn rounded-lg px-3 py-1.5 text-[11.5px] font-semibold text-slate-600">3D 實機截圖</button>
          <button type="button" data-hw7-view="live" aria-selected="false" class="sub-tab-btn rounded-lg px-3 py-1.5 text-[11.5px] font-semibold text-slate-600">▶ 啟動 3D 場景</button>
          <button type="button" data-hw7-view="edge" aria-selected="false" class="sub-tab-btn rounded-lg px-3 py-1.5 text-[11.5px] font-semibold text-slate-600">Cloudflare Edge</button>
        </div>
        <a href="${esc(cfg.liveUrl || proj.liveUrl || '#')}" target="_blank" rel="noopener"
           class="font-mono text-[10px] text-accent hover:text-blue-700 font-semibold">workers.dev ↗</a>
      </div>
      <div data-hw7-body></div>
    `;

    const body = $('[data-hw7-body]', host);

    function paint() {
      $$('[data-hw7-view]', host).forEach((b) => {
        b.setAttribute('aria-selected', String(b.dataset.hw7View === view));
      });

      if (view === 'shots') {
        buildScreenshotCarousel(body, proj.screenshots || [], 'HW7 / KINMEN 3D DARK SKY');
      } else if (view === 'live') {
        body.innerHTML = `
          <div class="rounded-2xl border border-slate-200 bg-slate-950 overflow-hidden shadow-sm">
            <div class="flex items-center justify-between px-4 py-2.5 bg-slate-900 border-b border-slate-800">
              <span class="font-mono text-[10px] text-slate-400 tracking-wider">LIVE INTERACTIVE · THREE.JS WEBGL</span>
              <a href="${esc(cfg.liveUrl)}" target="_blank" rel="noopener" class="font-mono text-[10px] text-blue-300 hover:text-blue-200">新分頁全螢幕開啟 ↗</a>
            </div>
            <div class="relative aspect-video bg-slate-950">
              <iframe src="${esc(cfg.iframeSrc || '../HW7/index.html')}" title="金門 3D 暗空與光影足跡地圖"
                      class="w-full h-full border-0" allow="fullscreen"></iframe>
            </div>
          </div>
          <p class="mt-2 text-[11.5px] text-slate-500">提示：可直接滑鼠拖曳旋轉五鄉鎮地形與點擊光點；切回「3D 實機截圖」將自動卸載 WebGL。</p>
        `;
      } else {
        body.innerHTML = `
          <div class="rounded-2xl bg-slate-950 text-slate-200 p-5 border border-slate-800 shadow-soft">
            <div class="flex items-center justify-between">
              <span class="font-mono text-[10px] tracking-[0.18em] text-slate-400">CLOUDFLARE WORKERS STATIC ASSETS</span>
              <span class="inline-flex items-center gap-1.5 font-mono text-[10px] text-emerald-400"><span class="w-1.5 h-1.5 rounded-full bg-emerald-400"></span>ONLINE</span>
            </div>

            <div class="mt-3.5 grid sm:grid-cols-3 gap-2.5">
              ${(cfg.edgeFlow || []).map((f) => `
                <div class="rounded-xl bg-white/[0.04] border border-white/10 p-3">
                  <div class="font-mono text-[9.5px] text-blue-300">STEP ${esc(f.step)}</div>
                  <div class="mt-1 text-[12px] font-bold text-white">${esc(f.title)}</div>
                  <div class="mt-1 text-[11px] leading-5 text-slate-400">${esc(f.desc)}</div>
                </div>
              `).join('')}
            </div>

            <div class="mt-3.5 rounded-xl bg-black/50 border border-white/10 overflow-hidden">
              <div class="flex items-center justify-between px-3.5 py-2 border-b border-white/10">
                <span class="font-mono text-[10px] text-slate-400">wrangler.toml</span>
                <button type="button" data-copy-wrangler class="text-slate-400 hover:text-white transition" aria-label="複製 wrangler.toml">${icon('copy', 'w-3.5 h-3.5')}</button>
              </div>
              <pre class="code-block p-3.5 text-blue-200 overflow-x-auto code-scroll"><code>${esc(cfg.wranglerToml || '')}</code></pre>
            </div>
          </div>
        `;
        $('[data-copy-wrangler]', body)?.addEventListener('click', () => copyText(cfg.wranglerToml || 'wrangler deploy'));
      }
      refreshIcons();
    }

    $$('[data-hw7-view]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        view = btn.dataset.hw7View;
        paint();
      });
    });

    paint();
  }

  /* ---------- 6. HW8 pyvision-bot ---------- */
  function buildHw8Panel(host, proj) {
    const demo = proj.terminalDemo || {};
    host.innerHTML = `
      <div class="rounded-2xl bg-slate-950 border border-slate-800 p-3.5 mb-3.5 shadow-sm">
        <div class="flex items-center justify-between gap-3">
          <div class="flex items-center gap-2.5 min-w-0">
            <span class="rounded-md bg-emerald-500/15 border border-emerald-500/25 px-2 py-0.5 font-mono text-[10px] text-emerald-300 shrink-0">PyPI v${esc(demo.version || '0.1.0')}</span>
            <code class="font-mono text-[13px] text-white truncate"><span class="text-slate-500">$</span> ${esc(demo.pipInstallCmd || 'pip install pyvision-bot')}</code>
          </div>
          <button type="button" data-copy-pip class="inline-flex items-center gap-1.5 rounded-lg bg-blue-600 hover:bg-blue-500 text-white px-3 py-1.5 text-[11px] font-semibold transition shrink-0">
            ${icon('copy', 'w-3.5 h-3.5')} 複製指令
          </button>
        </div>
      </div>
      <div data-hw8-term></div>
    `;

    $('[data-copy-pip]', host)?.addEventListener('click', () => copyText(demo.pipInstallCmd || 'pip install pyvision-bot'));
    buildTerminalPanel($('[data-hw8-term]', host), demo);
  }

  /* ---------- 7. HW9 llm-to-agent ---------- */
  function buildHw9Panel(host, proj) {
    const cfg = proj.interactiveConfig || {};
    const steps = cfg.steps || [];
    const chapters = cfg.chapters || [];
    let view = 'steps';
    let stepIdx = 0;

    host.innerHTML = `
      <div class="flex flex-wrap items-center justify-between gap-2 mb-3.5">
        <div class="inline-flex p-1 rounded-xl bg-white border border-slate-200/90 shadow-sm" role="tablist">
          <button type="button" data-hw9-view="steps" aria-selected="true" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">五階段演進步驟</button>
          <button type="button" data-hw9-view="chapters" aria-selected="false" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">8 章教材對照</button>
        </div>
        <span class="font-mono text-[10px] text-slate-400">ZERO FRAMEWORK</span>
      </div>
      <div data-hw9-body></div>
    `;

    const body = $('[data-hw9-body]', host);

    function paintSteps() {
      const s = steps[stepIdx];
      body.innerHTML = `
        <div class="flex flex-wrap gap-1.5">
          ${steps.map((item, i) => `
            <button type="button" data-hw9-step="${i}"
                    class="step-btn ${i === stepIdx ? 'active' : 'bg-white border-slate-200 text-slate-600 hover:border-slate-300'} rounded-xl border px-3 py-1.5 text-[11.5px] font-semibold">
              ${esc(item.step)}
            </button>
          `).join('')}
        </div>

        ${s ? `
          <div class="mt-3 rounded-2xl border border-slate-200/90 bg-white p-4 sm:p-5">
            <div class="flex flex-wrap items-center justify-between gap-2">
              <h4 class="text-base font-bold text-ink">${esc(s.step)} · ${esc(s.title)}</h4>
              <span class="font-mono text-[10.5px] text-blue-700 bg-blue-50 border border-blue-100 rounded-md px-2 py-0.5">${esc(s.file)}</span>
            </div>
            <p class="mt-1.5 text-[12.5px] leading-6 text-slate-600">${esc(s.problemSolved)}</p>

            <div class="mt-3 rounded-xl bg-slate-950 border border-slate-800 overflow-hidden">
              <div class="flex items-center justify-between gap-2 px-3.5 py-2 bg-slate-900 border-b border-slate-800">
                <code class="font-mono text-[10.5px] text-blue-300 truncate">$ ${esc(s.cmd)}</code>
                <button type="button" data-copy-hw9 class="text-slate-400 hover:text-white transition shrink-0" aria-label="複製指令">${icon('copy', 'w-3.5 h-3.5')}</button>
              </div>
              <pre class="code-block p-3.5 text-emerald-200 overflow-x-auto code-scroll"><code>${esc(s.output)}</code></pre>
            </div>
          </div>
        ` : ''}
      `;

      $$('[data-hw9-step]', body).forEach((btn) => {
        btn.addEventListener('click', () => {
          stepIdx = Number(btn.dataset.hw9Step);
          paintSteps();
        });
      });
      $('[data-copy-hw9]', body)?.addEventListener('click', () => {
        if (s) copyText(s.cmd);
      });
      refreshIcons();
    }

    function paintChapters() {
      body.innerHTML = `
        <div class="rounded-2xl border border-slate-200/90 bg-white p-4 space-y-2 max-h-[340px] overflow-y-auto light-scroll">
          ${chapters.map((c) => `
            <div class="flex flex-wrap items-center justify-between gap-2 rounded-xl border border-slate-100 bg-slate-50/70 px-3.5 py-2">
              <div class="min-w-0">
                <span class="font-mono text-[10px] font-bold text-accent mr-2">${esc(c.ch)}</span>
                <span class="text-[12.5px] font-bold text-ink">${esc(c.title)}</span>
              </div>
              <span class="rounded-md bg-white border border-slate-200 px-2 py-0.5 font-mono text-[10px] text-slate-600 shrink-0">${esc(c.codeRef)}</span>
            </div>
          `).join('')}
        </div>
      `;
    }

    function paint() {
      $$('[data-hw9-view]', host).forEach((b) => {
        b.setAttribute('aria-selected', String(b.dataset.hw9View === view));
      });
      if (view === 'steps') paintSteps();
      else paintChapters();
    }

    $$('[data-hw9-view]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        view = btn.dataset.hw9View;
        paint();
      });
    });

    paint();
  }

  /* ---------- 8. HW10 Lean 4 ---------- */
  function buildHw10Panel(host, proj) {
    const cfg = proj.interactiveConfig || {};
    const metrics = cfg.engineeringMetrics || [];
    const domains = cfg.domains || [];
    let view = 'audit';
    let domIdx = 0;

    host.innerHTML = `
      <div class="flex flex-wrap items-center justify-between gap-2 mb-3.5">
        <div class="inline-flex p-1 rounded-xl bg-white border border-slate-200/90 shadow-sm" role="tablist">
          <button type="button" data-hw10-view="audit" aria-selected="true" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">公理稽核與 CI</button>
          <button type="button" data-hw10-view="domains" aria-selected="false" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">四大數學領域</button>
        </div>
        <span class="font-mono text-[10px] text-emerald-700 bg-emerald-50 border border-emerald-200 rounded-full px-2.5 py-0.5">ZERO SORRYAX</span>
      </div>
      <div class="grid grid-cols-2 gap-2.5 mb-3.5">
        ${metrics.map((m) => `
          <div class="rounded-xl border border-slate-200/90 bg-white p-3">
            <div class="font-mono text-[9.5px] text-slate-400">${esc(m.label)}</div>
            <div class="mt-0.5 font-display text-sm font-black text-ink">${esc(m.value)}</div>
            <div class="mt-0.5 text-[10.5px] text-slate-500 leading-4 truncate">${esc(m.sub)}</div>
          </div>
        `).join('')}
      </div>
      <div data-hw10-body></div>
    `;

    const body = $('[data-hw10-body]', host);

    function paintDomains() {
      const d = domains[domIdx];
      body.innerHTML = `
        <div class="flex flex-wrap gap-1.5 mb-3">
          ${domains.map((item, i) => `
            <button type="button" data-hw10-dom="${i}"
                    class="step-btn ${i === domIdx ? 'active' : 'bg-white border-slate-200 text-slate-600 hover:border-slate-300'} rounded-xl border px-3 py-1.5 text-[11.5px] font-semibold">
              ${esc(item.name)}
            </button>
          `).join('')}
        </div>
        ${d ? `
          <div class="rounded-2xl border border-slate-200/90 bg-white p-4">
            <ul class="space-y-1.5">
              ${(d.theorems || []).map((t) => `
                <li class="flex items-start gap-2 text-[12px] leading-6 text-slate-700">
                  <span class="mt-1 inline-flex h-4 w-4 shrink-0 items-center justify-center rounded-full bg-emerald-50 border border-emerald-200 text-emerald-600">${icon('check', 'w-2.5 h-2.5')}</span>
                  <span>${esc(t)}</span>
                </li>
              `).join('')}
            </ul>
          </div>
        ` : ''}
      `;

      $$('[data-hw10-dom]', body).forEach((btn) => {
        btn.addEventListener('click', () => {
          domIdx = Number(btn.dataset.hw10Dom);
          paintDomains();
        });
      });
      refreshIcons();
    }

    function paint() {
      $$('[data-hw10-view]', host).forEach((b) => {
        b.setAttribute('aria-selected', String(b.dataset.hw10View === view));
      });
      if (view === 'audit') buildTerminalPanel(body, proj.terminalDemo);
      else paintDomains();
    }

    $$('[data-hw10-view]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        view = btn.dataset.hw10View;
        paint();
      });
    });

    paint();
  }

  /* ---------- 9. DeepShield ---------- */
  function buildDeepShieldPanel(host, proj) {
    const cfg = proj.interactiveConfig || {};
    const modes = cfg.modes || {};
    const weights = cfg.weights || [];
    let modeKey = 'modeA';

    host.innerHTML = `
      <div class="flex flex-wrap items-center justify-between gap-2 mb-3.5">
        <div class="inline-flex p-1 rounded-xl bg-white border border-slate-200/90 shadow-sm" role="tablist">
          <button type="button" data-ds-key="modeA" aria-selected="true" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">模式 A｜事後深度鑑定</button>
          <button type="button" data-ds-key="modeB" aria-selected="false" class="sub-tab-btn rounded-lg px-3.5 py-1.5 text-[11.5px] font-semibold text-slate-600">模式 B｜Chrome MV3 即時盾</button>
        </div>
        <span class="font-mono text-[10px] text-blue-700 bg-blue-50 border border-blue-100 rounded-md px-2.5 py-1">trust = 100 - fake_prob</span>
      </div>

      <div data-ds-body></div>

      <div class="mt-3.5 rounded-2xl border border-slate-200/90 bg-white p-4">
        <div class="flex items-center justify-between mb-2.5">
          <span class="font-mono text-[10px] tracking-[0.16em] text-slate-400">FOUR-DIMENSION WEIGHTS</span>
          <span class="font-mono text-[10px] text-slate-500">30% + 30% + 25% + 15%</span>
        </div>
        <div class="grid sm:grid-cols-2 gap-3" data-ds-weights>
          ${weights.map((w) => `
            <div>
              <div class="flex items-center justify-between text-[12px]">
                <span class="font-bold text-ink">${esc(w.name.split('（')[0])}</span>
                <span class="font-mono font-bold text-slate-700">${w.weight}%</span>
              </div>
              <div class="mt-1 h-2 rounded-full bg-slate-100 overflow-hidden">
                <div class="weight-bar h-full rounded-full" data-weight="${w.weight}" style="background:${esc(w.color)}"></div>
              </div>
            </div>
          `).join('')}
        </div>
      </div>

      ${(proj.screenshots && proj.screenshots.length) ? `
        <div class="mt-3.5 rounded-[6px] border border-[#C2C8CE] bg-[#E7EAED] p-3.5">
          <div class="flex items-center justify-between gap-2 pb-2.5 mb-3 border-b border-[#C8CED4]">
            <span class="font-mono text-[10.5px] font-semibold tracking-[0.16em] text-slate-600">LIVE SCREENSHOTS · 實機操作截圖</span>
            <span class="font-mono text-[10px] text-slate-500">支援切換與點擊燈箱放大</span>
          </div>
          <div data-ds-shots></div>
        </div>
      ` : ''}
    `;

    const body = $('[data-ds-body]', host);
    const shotsHost = $('[data-ds-shots]', host);
    if (shotsHost && proj.screenshots && proj.screenshots.length) {
      buildScreenshotCarousel(shotsHost, proj.screenshots, 'DEEPSHIELD / LIVE SCREENSHOTS');
    }

    function animateWeights() {
      const bars = $$('[data-weight]', host);
      bars.forEach((b) => { b.style.width = '0%'; });
      requestAnimationFrame(() => {
        requestAnimationFrame(() => {
          bars.forEach((b) => { b.style.width = `${b.dataset.weight}%`; });
        });
      });
    }

    function paintMode() {
      const m = modes[modeKey];
      $$('[data-ds-key]', host).forEach((b) => {
        b.setAttribute('aria-selected', String(b.dataset.dsKey === modeKey));
      });
      if (!m) return;

      body.innerHTML = `
        <div class="rounded-2xl border border-slate-200/90 bg-white p-4">
          <div class="flex flex-wrap items-center justify-between gap-2">
            <span class="font-mono text-[10px] font-semibold tracking-wider text-blue-700 bg-blue-50 border border-blue-100 rounded-full px-2.5 py-0.5">${esc(m.badge)}</span>
            <span class="font-mono text-[10.5px] text-slate-500">${esc(m.endpoint)}</span>
          </div>
          <p class="mt-2 text-[12.5px] leading-6 text-slate-600">${esc(m.description)}</p>

          <div class="mt-3 grid sm:grid-cols-2 gap-2.5">
            <div class="rounded-xl bg-slate-950 border border-slate-800 overflow-hidden">
              <div class="px-3 py-1.5 bg-slate-900 border-b border-slate-800 font-mono text-[9.5px] text-slate-400">REQUEST</div>
              <pre class="code-block p-3 text-blue-200 overflow-x-auto code-scroll max-h-[150px]"><code>${esc(m.requestSample)}</code></pre>
            </div>
            <div class="rounded-xl bg-slate-950 border border-slate-800 overflow-hidden">
              <div class="px-3 py-1.5 bg-slate-900 border-b border-slate-800 font-mono text-[9.5px] text-emerald-400">RESPONSE</div>
              <pre class="code-block p-3 text-emerald-200 overflow-x-auto code-scroll max-h-[150px]"><code>${esc(m.responseSample)}</code></pre>
            </div>
          </div>
        </div>
      `;
      animateWeights();
    }

    $$('[data-ds-key]', host).forEach((btn) => {
      btn.addEventListener('click', () => {
        modeKey = btn.dataset.dsKey;
        paintMode();
      });
    });

    paintMode();
  }

  /* ================= STACK, MINDSET & FOOTER ================= */
  function renderStack() {
    const host = $('#stack-grid');
    if (host && S && S.stack) {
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
    if (mindset && S && S.mindset) {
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
              <li class="flex items-start gap-2 text-[11.5px] leading-5 text-slate-500">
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
    if (!host || !S || !S.footerLinks) return;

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
    if (!box || !gallery.length) return;
    lightboxState.open = true;
    lightboxState.gallery = gallery;
    lightboxState.index = index;
    paintLightbox();
    box.classList.remove('hidden-lb');
    box.setAttribute('aria-hidden', 'false');
    document.body.classList.add('lightbox-open');
    if (playMode && autoPlay) updateAutoPlayButtonState(true);
    refreshIcons();
  }

  function paintLightbox() {
    const gallery = lightboxState.gallery;
    const shot = gallery[lightboxState.index];
    if (!shot) return;
    $('#lb-img').src = shot.src;
    $('#lb-img').alt = shot.title;
    $('#lb-title').textContent = shot.title;
    $('#lb-caption').textContent = shot.caption || '';
    $('#lb-counter').textContent = `${String(lightboxState.index + 1).padStart(2, '0')} / ${String(gallery.length).padStart(2, '0')}`;
    const multiple = gallery.length > 1;
    $('#lb-prev').classList.toggle('hidden', !multiple);
    $('#lb-next').classList.toggle('hidden', !multiple);
  }

  function closeLightbox() {
    const box = $('#lightbox');
    if (!box) return;
    lightboxState.open = false;
    box.classList.add('hidden-lb');
    box.setAttribute('aria-hidden', 'true');
    document.body.classList.remove('lightbox-open');
    if (playMode && autoPlay) updateAutoPlayButtonState();
  }

  function moveLightbox(delta) {
    const gallery = lightboxState.gallery;
    if (!gallery.length) return;
    lightboxState.index = (lightboxState.index + delta + gallery.length) % gallery.length;
    paintLightbox();
  }

  /* ================= SECTION DOTS, REVEAL & PROGRESS ================= */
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
    }, { rootMargin: '-38% 0px -48% 0px', threshold: [0, 0.15, 0.4, 0.75] });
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
    }, { rootMargin: '0px 0px -10% 0px', threshold: 0.06 });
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

  /* ================= KEYBOARD & HASH ROUTING ================= */
  function bindKeyboard() {
    document.addEventListener('keydown', (event) => {
      const key = event.key;
      const active = document.activeElement;
      if (active && (['INPUT', 'TEXTAREA', 'SELECT'].includes(active.tagName) || active.isContentEditable)) return;

      if (lightboxState.open) {
        if (key === 'Escape') { event.preventDefault(); closeLightbox(); }
        else if (key === 'ArrowLeft') { event.preventDefault(); moveLightbox(-1); }
        else if (key === 'ArrowRight') { event.preventDefault(); moveLightbox(1); }
        return;
      }

      if (key === 'Escape' && playMode) {
        event.preventDefault();
        exitPlayMode();
        return;
      }

      if ((key === ' ' || event.code === 'Space') && playMode) {
        event.preventDefault();
        toggleAutoPlay();
        return;
      }

      if ((key === 'p' || key === 'P') && !event.ctrlKey && !event.metaKey && !event.altKey) {
        event.preventDefault();
        if (playMode) exitPlayMode();
        else enterPlayMode();
        return;
      }

      if (key === 'ArrowLeft') {
        event.preventDefault();
        selectModule(activeIndex - 1, { updateHash: true, scrollToConsole: false, centerDock: true });
        return;
      }
      if (key === 'ArrowRight') {
        event.preventDefault();
        selectModule(activeIndex + 1, { updateHash: true, scrollToConsole: false, centerDock: true });
        return;
      }

      if (playMode) return;

      if (key === 'PageDown') {
        event.preventDefault();
        goToSection(activeSection + 1);
      } else if (key === 'PageUp') {
        event.preventDefault();
        goToSection(activeSection - 1);
      }
    });
  }

  function applyHash(shouldScroll) {
    const hash = (window.location.hash || '').replace(/^#/, '').toLowerCase();
    if (!hash) return false;
    const idx = PROJECTS.findIndex((p) => p.id.toLowerCase() === hash);
    if (idx >= 0) {
      selectModule(idx, { updateHash: false, scrollToConsole: shouldScroll, centerDock: true });
      return true;
    }
    return false;
  }

  /* ================= INIT ================= */
  function init() {
    renderHero();
    bindDock();

    if (!applyHash(true)) {
      selectModule(0, { updateHash: false, scrollToConsole: false, centerDock: false });
    }

    renderStack();
    renderFooterLinks();
    buildSectionDots();
    watchSections();
    watchReveal();
    bindKeyboard();

    window.addEventListener('hashchange', () => applyHash(true));

    $('#lb-close')?.addEventListener('click', closeLightbox);
    $('#lb-prev')?.addEventListener('click', () => moveLightbox(-1));
    $('#lb-next')?.addEventListener('click', () => moveLightbox(1));
    $('#lightbox')?.addEventListener('click', (event) => {
      if (event.target === event.currentTarget) closeLightbox();
    });
    $('#lb-img')?.addEventListener('click', (event) => event.stopPropagation());

    window.addEventListener('scroll', updateProgress, { passive: true });
    window.addEventListener('resize', updateProgress);
    updateProgress();

    refreshIcons();
    setTimeout(refreshIcons, 350);
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', init);
  } else {
    init();
  }
})();
