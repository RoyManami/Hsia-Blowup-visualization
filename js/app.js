/* UI controller: runs the algorithm, turns frames into scenes, handles the
 * timeline, hover and the side panel. */
(function () {
  'use strict';
  const BU = window.BU;
  const $ = (id) => document.getElementById(id);

  const PRESETS = [
    { label: "Hsia Ex. 4.11: (z³ − z)/p, p = 3 (never stops; symbolic dynamics)", f: '(z^3 - z)/p', p: 3, N: 4 },
    { label: 'Hsia §3.1 remark: z² + z − 1/p², p = 5 (repelling fixed points)', f: 'z^2 + z - 1/p^2', p: 5, N: 3 },
    { label: 'Good reduction: z² + 1, p = 5 (no blow-ups)', f: 'z^2 + 1', p: 5, N: 4 },
    { label: 'Potential good reduction: z²/p⁴, p = 3 (stops at X₃)', f: 'z^2/p^4', p: 3, N: 6 },
    { label: 'Non-polynomial: (z² + p²)/(p z), p = 2 (stops at X₂)', f: '(z^2 + p^2)/(p z)', p: 2, N: 6 },
    { label: 'Ramified repelling points: z² − 1/p, p = 3 (stops at X₁)', f: 'z^2 - 1/p', p: 3, N: 6 },
    { label: 'Degree-2 closed points: (z² + 1)/p, p = 3', f: '(z^2 + 1)/p', p: 3, N: 3 },
    { label: 'Ex. 4.11 with l = 2: (z² − z)/p, p = 2', f: '(z^2 - z)/p', p: 2, N: 5 },
    { label: 'Repelling fixed point: z/p, p = 3 (a chain)', f: 'z/p', p: 3, N: 5 },
  ];

  // Canvas colours for day and night mode (the page itself is themed in CSS).
  const THEMES = {
    light: {
      bg: [0.965, 0.969, 0.98], axis: [0.6, 0.64, 0.72, 1], gen: [0.32, 0.37, 0.47, 1], dot: [0.25, 0.3, 0.4, 1],
      node: [0.12, 0.15, 0.22, 0.9], muted: '#687389', label: '#2a3142', heading: '#4a5468',
      stages: ['#2b3340', '#0b84c6', '#e07b00', '#8b3fd9', '#1f9d55', '#d6336c', '#b08900', '#2f6fde', '#e03e52', '#0f9f7a', '#6d4ad6', '#d9652b', '#3d7fd9'],
      red: '#d7263d', amber: '#e39b00',
      sec: { user: [0.2, 0.38, 0.85, 0.6], fix: [0.08, 0.58, 0.3, 0.75], rep: [0.85, 0.14, 0.2, 0.75] },
      secTxt: { user: '#2f5bd3', fix: '#157a3b', rep: '#c21f35' },
    },
    dark: {
      bg: [0.055, 0.063, 0.086], axis: [0.45, 0.5, 0.6, 1], gen: [0.62, 0.67, 0.78, 1], dot: [0.85, 0.88, 0.95, 1],
      node: [0.95, 0.96, 1, 0.9], muted: '#8b94a8', label: '#cfd6e4', heading: '#aab4c8',
      stages: ['#e6ebf3', '#4fc3f7', '#ffb74d', '#c084fc', '#6fdc8c', '#f472b6', '#facc15', '#60a5fa', '#fb7185', '#34d399', '#a78bfa', '#fdba74', '#93c5fd'],
      red: '#ff5a5f', amber: '#ffc24b',
      sec: { user: [0.6, 0.75, 1, 0.55], fix: [0.45, 0.9, 0.6, 0.75], rep: [1, 0.45, 0.45, 0.75] },
      secTxt: { user: '#9fb8ff', fix: '#7ee0a0', rep: '#ff8a8a' },
    },
  };
  let themeName = document.documentElement.dataset.theme === 'dark' ? 'dark' : 'light';
  let TH = THEMES[themeName];
  const hex2rgb = (h, a) => [parseInt(h.slice(1, 3), 16) / 255, parseInt(h.slice(3, 5), 16) / 255, parseInt(h.slice(5, 7), 16) / 255, a === undefined ? 1 : a];
  const stageColor = (i) => TH.stages[i % TH.stages.length];

  // Geometry of the frame around the special fibre; set after each layout.
  let GEN_X = -5.6;     // x position of the generic fibre
  let BASE_Y = -3.9;    // y of the Spec Z_(p) line
  let FIB = [-0.3, 6];  // y-range of the fibres (that of E_0)
  function setGeometry() {
    const bb = lay.bbox;
    const W = bb[2] - bb[0], H = bb[3] - bb[1];
    const r0 = BU.curvePoint(lay.root, 0), r1 = BU.curvePoint(lay.root, 1);
    FIB = [r0[1], r1[1]];
    // keep the X_0 part (generic fibre ... E_0) to a small share of the picture
    GEN_X = bb[0] - Math.max(2.6, 0.22 * Math.max(W, H));
    BASE_Y = bb[1] - Math.max(0.9, 0.05 * H);
  }

  let R = null;          // renderer
  let res = null;        // algorithm result
  let lay = null;        // layout
  let cur = 0;           // current frame
  let anim = null;       // { start, orbit }
  let playing = false, playTimer = null;
  let hoverItems = [];   // for hit testing
  let dirty = true;
  let input = null;      // { F, G, p, N, src }
  let sectionPts = [];   // parsed sections
  let fixedPts = [];     // rational fixed points

  // ------------------------------------------------------------------ setup
  function init() {
    const sel = $('presets');
    PRESETS.forEach((pr, i) => { const o = document.createElement('option'); o.value = i; o.textContent = pr.label; sel.appendChild(o); });
    sel.addEventListener('change', () => {
      if (sel.value === '') return;
      const pr = PRESETS[+sel.value];
      $('fz').value = pr.f; $('prime').value = pr.p; $('maxN').value = pr.N;
      sel.value = '';
      start();
    });
    $('inputs').addEventListener('submit', (e) => { e.preventDefault(); start(); });
    try {
      R = new BU.Renderer($('gl'), $('txt'));
    } catch (e) {
      $('caption').innerHTML = '<span class="err">' + esc(e.message) + '</span>';
      return;
    }
    $('first').onclick = () => go(0);
    $('prev').onclick = () => go(cur - 1);
    $('next').onclick = () => go(cur + 1, true);
    $('last').onclick = () => go(res ? res.frames.length - 1 : 0);
    $('play').onclick = togglePlay;
    $('slider').oninput = (e) => go(+e.target.value);
    $('fitBtn').onclick = fit;
    document.querySelectorAll('[data-view]').forEach((a) => a.addEventListener('click', (e) => {
      e.preventDefault(); showView(a.dataset.view);
    }));
    window.addEventListener('hashchange', () => showView(location.hash === '#about' ? 'about' : 'app', true));
    if (location.hash === '#about') showView('about', true);
    $('zoomIn').onclick = () => zoomBy(1.4);
    $('zoomOut').onclick = () => zoomBy(1 / 1.4);
    $('pngBtn').onclick = savePNG;
    $('svgBtn').onclick = saveSVG;
    $('recBtn').onclick = toggleRecord;
    $('themeBtn').onclick = () => setTheme(themeName === 'dark' ? 'light' : 'dark');
    setTheme(themeName);
    $('panelBtn').onclick = () => { $('panel').classList.toggle('hidden'); dirty = true; };
    $('sections').addEventListener('change', () => { parseSections(); dirty = true; });
    $('showFixed').addEventListener('change', () => { dirty = true; });
    window.addEventListener('keydown', (e) => {
      if (e.target.tagName === 'INPUT' || e.target.tagName === 'SELECT') return;
      if (e.key === 'ArrowRight') { go(cur + 1, true); e.preventDefault(); }
      else if (e.key === 'ArrowLeft') { go(cur - 1); e.preventDefault(); }
      else if (e.key === ' ') { togglePlay(); e.preventDefault(); }
    });
    setupMouse();
    window.addEventListener('resize', () => { dirty = true; });
    requestAnimationFrame(loop);
    // initial run
    const params = new URLSearchParams(location.search);
    if (params.get('f')) $('fz').value = params.get('f');
    if (params.get('p')) $('prime').value = params.get('p');
    if (params.get('N')) $('maxN').value = params.get('N');
    start();
  }

  function showView(v, fromHash) {
    const about = v === 'about';
    document.body.classList.toggle('about-view', about);
    $('about').hidden = !about;
    document.querySelectorAll('#nav a').forEach((a) => a.classList.toggle('on', a.dataset.view === v));
    if (!fromHash) {
      const u = new URL(location.href); u.hash = about ? 'about' : '';
      history.replaceState(null, '', u.href.replace(/#$/, ''));
    }
    if (!about) { stopPlay(); dirty = true; }
  }

  function setTheme(name) {
    themeName = name; TH = THEMES[name];
    document.documentElement.dataset.theme = name;
    try { localStorage.setItem('bu-theme', name); } catch (e) { /* private mode */ }
    const b = $('themeBtn');
    b.textContent = name === 'dark' ? '☀' : '☾';
    b.title = name === 'dark' ? 'Switch to day mode' : 'Switch to night mode';
    if (R) { R.bg = TH.bg; R.defaultLabel = TH.label; }
    if (res) { buildSummary(); buildStageChips(); updatePanel(); }
    dirty = true;
  }

  function esc(s) { return String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c])); }
  function isPrime(n) { if (n < 2 || n !== Math.floor(n)) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; }

  // ------------------------------------------------------------------ run
  function start() {
    stopPlay();
    const src = $('fz').value.trim();
    const p = parseInt($('prime').value, 10);
    let N = parseInt($('maxN').value, 10);
    if (!isPrime(p)) return showError('p must be a prime (2 ≤ p ≤ 997).');
    if (!(N >= 0)) N = 0;
    N = Math.min(N, 12); $('maxN').value = N;
    let F, G;
    try {
      const r = BU.parseRF(src, p);
      ({ F, G } = BU.toIntegerPair(r));
      const D = Math.max(F.length, G.length) - 1;
      if (D < 1) return showError('f(z) is constant; it must have degree ≥ 1.');
    } catch (e) { return showError('Could not read f(z): ' + e.message); }
    input = { F, G, p, N, src };
    $('busy').hidden = false;
    const u = new URL(location.href); u.searchParams.set('f', src); u.searchParams.set('p', p); u.searchParams.set('N', N);
    history.replaceState(null, '', u);
    setTimeout(() => {
      try {
        res = BU.run({ p, F, G, N, maxVerts: 4000, timeLimitMs: 25000 });
      } catch (e) {
        $('busy').hidden = true;
        return showError(e.message);
      }
      $('busy').hidden = true;
      fixedPts = computeFixedPoints(F, G, p);
      parseSections();
      lay = BU.computeLayout(res, extraSectionPoints());
      setGeometry();
      buildSummary();
      buildLog();
      buildStageChips();
      $('slider').max = res.frames.length - 1;
      cur = 0; anim = null;
      const st = parseInt(new URLSearchParams(location.search).get('step'), 10);
      go(st > 0 ? st - 1 : 0);
      fit();
    }, 20);
  }

  function showError(msg) {
    res = null; lay = null;
    $('caption').innerHTML = '<span class="err">' + esc(msg) + '</span>';
    $('summary').innerHTML = ''; $('fixed').innerHTML = ''; $('stepInfo').innerHTML = ''; $('compList').innerHTML = ''; $('log').innerHTML = '';
    $('stageChips').innerHTML = '';
    R.setLines([]); R.setPoints([]); R.setLabels([]);
    dirty = true;
  }

  // ------------------------------------------------------------------ math helpers for the panel
  function polyQ(a) { return a.map((x) => BU.Q(x)); }
  function computeFixedPoints(F, G, p) {
    const P = BigInt(p);
    const out = [];
    // F - z G
    const n = Math.max(F.length, G.length + 1);
    const H = [];
    for (let i = 0; i < n; i++) H.push((F[i] || 0n) - (i > 0 ? (G[i - 1] || 0n) : 0n));
    const rr = BU.rationalRoots(H);
    const Fq = polyQ(F), Gq = polyQ(G), dF = BU.pderiv(Fq), dG = BU.pderiv(Gq);
    for (const z0 of rr.roots) {
      const g = BU.peval(Gq, z0);
      if (BU.qzero(g)) continue;
      const num = BU.qsub(BU.qmul(BU.peval(dF, z0), g), BU.qmul(BU.peval(Fq, z0), BU.peval(dG, z0)));
      const lam = BU.qdiv(num, BU.qmul(g, g));
      out.push({ z: z0, lam, v: BU.qval(lam, P) });
    }
    const degF = F.length - 1, degG = G.length - 1;
    while (degG >= 0 && G[degG] === 0n) break;
    if (degF > degG) {
      let lam;
      if (degF === degG + 1) lam = BU.Q(G[degG], F[degF]); else lam = BU.Q(0n);
      out.push({ inf: true, lam, v: BU.qval(lam, P) });
    }
    return { pts: out, complete: rr.complete };
  }

  function qToStr(q) { return BU.qstr(q); }

  // p-adic Teichmuller digits of a rational point (for sections)
  function pointDigits(q) {
    const dyn = res.dyn, p = BigInt(input.p), PREC = dyn.R.PREC;
    const pts = new Map();
    if (BU.qzero(q)) return { inf: false, dg: pts };
    const v = BU.qval(q, p);
    let n = q.n, d = q.d;
    if (v > 0) n /= p ** BigInt(v); else if (v < 0) d /= p ** BigInt(-v);
    const M = p ** BigInt(PREC);
    let x = BU.bmod(n * BU.binvmod(d, M), M);
    for (let i = 0; i < PREC - 2; i++) {
      const k = Number(x % p);
      if (k !== 0) {
        pts.set(v + i, k);
        const t = dyn.R.teich(k);
        const tv = t.c[0] * p ** BigInt(t.e);
        x = BU.bmod(x - tv, M);
      }
      x = x / p;
    }
    return { inf: false, dg: pts };
  }
  function dirPoint(vtx, pt) {
    if (pt.inf) return BU.INF;
    for (let i = Math.min(vtx.s, ...[...pt.dg.keys(), vtx.s]) ; i < vtx.s; i++) {
      if ((pt.dg.get(i) || 0) !== BU.digitAt(vtx, i)) return BU.INF;
    }
    for (const [i, k] of vtx.dg) if ((pt.dg.get(i) || 0) !== k) return BU.INF;
    return pt.dg.get(vtx.s) || 0;
  }
  function hitOf(pt, visible) {
    let v = BU.GAUSS;
    for (let guard = 0; guard < 500; guard++) {
      const d = dirPoint(v, pt);
      const nb = BU.neighbor(v, d);
      if (visible.has(nb.key)) { v = nb; continue; }
      return { from: v.key, dir: d };
    }
    return null;
  }
  function parseSections() {
    sectionPts = [];
    const txt = $('sections').value;
    for (let s of txt.split(',')) {
      s = s.trim(); if (!s) continue;
      if (s === '∞' || /^inf/i.test(s)) { sectionPts.push({ label: '∞', q: null }); continue; }
      try {
        const r = BU.parseRF(s, input ? input.p : 2);
        if (r.num.length > 1 || r.den.length > 1) continue;
        const q = r.num.length ? BU.qdiv(r.num[0], r.den[0]) : BU.Q(0n);
        sectionPts.push({ label: BU.qstr(q), q });
      } catch (e) { /* ignore */ }
    }
  }
  function allSections() {
    const list = sectionPts.map((s) => Object.assign({ kind: 'user' }, s));
    if ($('showFixed').checked && fixedPts) {
      for (const f of fixedPts.pts) {
        const label = f.inf ? '∞' : BU.qstr(f.z);
        const ex = list.find((x) => x.label === label);
        const kind = f.v < 0 ? 'rep' : 'fix';
        if (ex) ex.kind = kind; else list.push({ label, q: f.inf ? null : f.z, kind });
      }
    }
    return list;
  }
  function extraSectionPoints() {
    // make sure every section hit point at every stage gets a slot
    const out = [];
    if (!res) return out;
    const all = new Set(res.order);
    for (const s of allSections()) {
      const pt = s.q === null ? { inf: true } : pointDigits(s.q);
      for (const n of res.stages.concat([res.order.length])) {
        const vis = new Set(res.order.slice(0, n));
        const h = hitOf(pt, vis);
        if (h && all.has(h.from)) out.push(BU.pointFor(res, h.from, h.dir));
      }
    }
    return out;
  }

  // ------------------------------------------------------------------ text helpers
  const name = (rep) => (res.orbits.get(rep) ? res.orbits.get(rep).name : '?');
  const orbitName = (key) => name(res.orbitOf.get(key));
  function dirName(d) { return d === BU.INF ? '∞' : res.field.name(d); }
  function supInt(n) { return BU.supDigits(n); }
  function discStr(v) {
    const p = input.p;
    const terms = v.dg.map(([i, k]) => {
      const kn = res.field.name(k);
      const coef = k === 1 ? '' : '[' + kn + ']';
      if (i === 0) return coef || '1';
      return (coef ? coef + '·' : '') + p + (i === 1 ? '' : supInt(i));
    });
    const a = terms.length ? terms.join(' + ') : '0';
    const rad = v.s === 0 ? '1' : p + supInt(-v.s);
    return 'D(' + a + ', ' + rad + ')';
  }
  function fieldStr(d) { return d === 1 ? 'F' + subp(input.p) : 'F' + subp(input.p) + supInt(d); }
  function subp(p) { return BU.subDigits(p); }
  function pointStr(pt) {
    // pt: { comp, dir, degree }
    const o = res.orbits.get(pt.comp);
    let s = 't = ' + dirName(pt.dir) + ' on ' + name(pt.comp);
    if (pt.degree > o.degree) s += ' (closed point of degree ' + pt.degree + ')';
    return s;
  }
  function locStr(m) {
    if (m.loc.type === 'comp') return '→ ' + orbitName(m.loc.key) + (m.localDeg > 1 ? ' <span class="muted">(degree ' + m.localDeg + ')</span>' : '');
    const pt = BU.pointFor(res, m.loc.key, m.loc.dir);
    return '↦ point ' + pointStr(pt) + ' <span class="muted">(contracted)</span>';
  }
  function frameMap(f) {
    for (let i = f; i >= 0; i--) {
      const fr = res.frames[i];
      if (fr.map) return { fr, i };
    }
    return null;
  }
  function stageOfFrame(fr) { return fr.stage; }

  // ------------------------------------------------------------------ panel
  function buildSummary() {
    const D = Math.max(input.F.length, input.G.length) - 1;
    const st = res.status;
    let status;
    if (st.done) {
      status = st.k === 0
        ? '<span class="green">φ already extends to a morphism P¹ → P¹ over Z<sub>(p)</sub> (good reduction).</span>'
        : '<span class="green">Stopped: φ<sub>' + st.k + '</sub> : (X<sub>' + st.k + '</sub>)<sup>sm</sup> → (X<sub>' + st.k + '</sub>)<sup>sm</sup> is a morphism.</span>';
    } else if (st.reason === 'N') status = '<span class="red">Not resolved by X<sub>' + st.k + '</sub> (N = ' + input.N + ').</span>';
    else if (st.reason === 'cap') status = '<span class="red">Stopped early: more than 4000 geometric components.</span>';
    else if (st.reason === 'time') status = '<span class="red">Stopped early: time limit reached.</span>';
    else if (st.reason === 'field') status = '<span class="red">Stopped at X<sub>' + st.k + '</sub>: the next stage needs residue field F<sub>' + input.p + '</sub><sup>' + st.fieldNeeded + '</sup>, beyond this app\'s limit.</span>';
    const comps = res.stages.map((n, i) => {
      let c = 0; for (const [, o] of res.orbits) if (o.stage <= i) c++;
      return 'X' + BU.subDigits(i) + ': ' + c;
    });
    $('summary').innerHTML =
      '<div>φ(z) = <span class="mono">' + esc(fracStr(input.F, input.G)) + '</span></div>' +
      '<div class="muted">degree ' + D + ', p = ' + input.p + ', residue fields inside ' + fieldStr(res.m) + '</div>' +
      '<div style="margin-top:6px">' + status + '</div>' +
      '<div class="muted small" style="margin-top:4px">Components: ' + comps.join(' · ') + '</div>';
    // fixed points
    const fx = fixedPts;
    let h = '';
    if (!fx.pts.length) h = '<div class="muted">No rational fixed points' + (fx.complete ? '' : ' found (coefficients too large to search all)') + '.</div>';
    let anyRep = false;
    for (const f of fx.pts) {
      const z = f.inf ? '∞' : BU.qstr(f.z);
      let kind;
      if (f.v < 0) { kind = '<span class="red">repelling</span>'; anyRep = true; }
      else if (f.v === 0) kind = 'indifferent';
      else kind = '<span class="green">attracting</span>';
      h += '<div>z = <span class="mono">' + esc(z) + '</span>: multiplier λ = <span class="mono">' + esc(BU.qstr(f.lam)) + '</span>, v<sub>p</sub>(λ) = ' + (f.v === Infinity ? '∞' : f.v) + ', ' + kind + '</div>';
    }
    if (anyRep) h += '<div class="small" style="margin-top:6px">A repelling rational fixed point means there is no weak Néron model (Prop. 4.1). Its section passes through a blown-up centre at every stage, so the process never stops.</div>';
    else if (fx.pts.length) h += '<div class="small muted" style="margin-top:6px">No repelling rational fixed points. Thm 3.1 gives no obstruction from fixed points; periodic points of higher period are not checked.</div>';
    $('fixed').innerHTML = h;
  }
  function polyStr(a) { return BU.polyStrInt(a, 'z'); }
  function fracStr(F, G) {
    const g = polyStr(G);
    if (g === '1') return polyStr(F);
    const wrap = (s) => (/[ ]/.test(s) ? '(' + s + ')' : s);
    return wrap(polyStr(F)) + ' / ' + wrap(g);
  }

  function frameCaption(fr, html) {
    const X = (i) => 'X' + (html ? '<sub>' + i + '</sub>' : BU.subDigits(i));
    if (fr.kind === 'check') {
      const i = fr.stage;
      if (!fr.fails.length) {
        if (i === 0) return '<span class="ok">φ extends to a morphism P¹ → P¹ over Z<sub>(p)</sub>: good reduction, so no blow-ups are needed.</span>';
        return '<span class="ok">Stage ' + i + ': φ<sub>' + i + '</sub> : ' + X(i) + '<sup>sm</sup> → ' + X(i) + '<sup>sm</sup> is a morphism, so the process stops at ' + X(i) + '.</span>';
      }
      const pts = groupPoints(fr.fails);
      return 'Stage ' + i + ': test φ<sub>' + i + '</sub> : ' + X(i) + '<sup>sm</sup> ⇢ ' + X(i) + '<sup>sm</sup>. It is <span class="bad">not a morphism</span>: ' +
        pts.length + ' closed point' + (pts.length > 1 ? 's' : '') + ' of indeterminacy (red).' +
        (fr.stage >= input.N ? ' N = ' + input.N + ' reached, so stop here.' : '');
    }
    if (fr.kind === 'blowup') {
      const o = res.orbits.get(fr.orbit);
      const pt = BU.pointFor(res, fr.centers[0].from, fr.centers[0].dir);
      return 'Building ' + X(fr.stage) + ' → ' + X(fr.stage - 1) + ': blow up the closed point ' + pointStr(pt) +
        '. Its exceptional curve is ' + o.name + ' ≅ P¹ over ' + fieldStr(o.degree) + '.';
    }
    if (fr.kind === 'resolved') {
      const added = fr.n - fr.nT;
      let c = 0; for (const [, o] of res.orbits) if (o.stage === fr.stage) c++;
      return '<span class="ok">φ now extends to a morphism ' + X(fr.stage) + '<sup>sm</sup> → ' + X(fr.stage - 1) + '<sup>sm</sup></span> (' + c + ' new component' + (c > 1 ? 's' : '') + (added !== c ? ', ' + added + ' geometric' : '') + ').';
    }
    if (fr.kind === 'abort') return '<span class="bad">Stopped: ' + (fr.reason === 'cap' ? 'too many components (limit 4000).' : 'time limit reached.') + '</span>';
    return '';
  }
  function groupPoints(list) {
    const seen = new Map();
    for (const x of list) { const pt = BU.pointFor(res, x.from, x.dir); if (!seen.has(pt.id)) seen.set(pt.id, pt); }
    return Array.from(seen.values());
  }

  function buildLog() {
    const ol = $('log'); ol.innerHTML = '';
    res.frames.forEach((fr, i) => {
      const li = document.createElement('li');
      li.innerHTML = frameCaption(fr, true).replace(/<span class="(ok|bad)">|<\/span>/g, '');
      li.onclick = () => go(i);
      ol.appendChild(li);
    });
  }
  function buildStageChips() {
    const box = $('stageChips'); box.innerHTML = '';
    res.frames.forEach((fr, i) => {
      if (fr.kind !== 'check') return;
      const c = document.createElement('span');
      c.className = 'chip'; c.dataset.frame = i;
      c.innerHTML = '<span class="sw" style="background:' + stageColor(fr.stage) + '"></span>X' + BU.subDigits(fr.stage);
      c.onclick = () => go(i);
      box.appendChild(c);
    });
  }

  function updatePanel() {
    const fr = res.frames[cur];
    $('caption').innerHTML = frameCaption(fr, true);
    $('slider').value = cur;
    $('stepNo').textContent = 'step ' + (cur + 1) + ' / ' + res.frames.length;
    let lastCheck = -1;
    for (let i = cur; i >= 0; i--) if (res.frames[i].kind === 'check') { lastCheck = i; break; }
    for (const c of $('stageChips').children) c.classList.toggle('on', +c.dataset.frame === lastCheck);
    // step info
    let h = '';
    if (fr.kind === 'check' && fr.fails.length) {
      h += '<div class="muted small">Points of indeterminacy of φ<sub>' + fr.stage + '</sub> : (X<sub>' + fr.stage + '</sub>)<sup>sm</sup> ⇢ (X<sub>' + fr.stage + '</sub>)<sup>sm</sup>:</div>';
      h += ptList(groupPoints(fr.fails));
    } else if (fr.kind === 'blowup') {
      const o = res.orbits.get(fr.orbit);
      const v = res.info.get(o.rep).v;
      h += '<div><span class="amber">Centre</span>: ' + esc(pointStr(BU.pointFor(res, fr.centers[0].from, fr.centers[0].dir))) + '</div>';
      h += '<div>New component <b>' + o.name + '</b>: ' + (o.degree > 1 ? 'Galois orbit of ' + o.degree + ' discs, e.g. ' : '') + '<span class="mono">' + esc(discStr(v)) + '</span></div>';
      const rest = groupPoints(fr.pending).filter((pt) => pt.id !== fr.orbit);
      if (rest.length) {
        h += '<div class="muted small" style="margin-top:6px">Still to blow up for ' + 'X<sub>' + fr.stage + '</sub> → X<sub>' + (fr.stage - 1) + '</sub>:</div>';
        h += ptList(rest);
      }
    } else if (fr.kind === 'resolved') {
      h += '<div>Every point of (X<sub>' + fr.stage + '</sub>)<sup>sm</sup> now maps into (X<sub>' + (fr.stage - 1) + '</sub>)<sup>sm</sup>. Next: test φ<sub>' + fr.stage + '</sub> against X<sub>' + fr.stage + '</sub> itself.</div>';
    } else if (fr.kind === 'check') {
      h += '<div class="green">No indeterminacy.</div>';
    }
    $('stepInfo').innerHTML = h || '<span class="muted">—</span>';
    // component list with phi
    const fm = frameMap(cur);
    const vis = visibleOrbits();
    let c = '';
    if (fm) {
      const tgt = fm.fr.kind === 'resolved' ? 'X<sub>' + (fm.fr.stage - 1) + '</sub>' : 'X<sub>' + fm.fr.stage + '</sub>';
      const src = 'X<sub>' + fm.fr.stage + '</sub>';
      c += '<div class="muted small" style="margin-bottom:4px">φ on generic points of components, ' + src + ' ⇢ ' + tgt + ':</div>';
      for (const m of fm.fr.map) {
        if (!vis.has(m.orbit)) continue;
        const o = res.orbits.get(m.orbit);
        const v = res.info.get(o.rep).v;
        c += '<div class="row"><span class="cname" style="color:' + stageColor(o.stage) + '">' + o.name + '</span>' +
          (o.degree > 1 ? '<span class="tag">' + fieldStr(o.degree) + '</span>' : '') +
          ' <span class="mono small">' + esc(discStr(v)) + '</span><br>&nbsp;&nbsp;' + locStr(m) + '</div>';
      }
    }
    $('compList').innerHTML = c;
    // log highlight
    const ol = $('log');
    Array.from(ol.children).forEach((li, i) => li.classList.toggle('cur', i === cur));
    const li = ol.children[cur]; if (li) { const top = li.offsetTop - ol.offsetTop; if (top < ol.scrollTop || top > ol.scrollTop + ol.clientHeight - 20) ol.scrollTop = top - 60; }
  }
  function ptList(pts) {
    const MAX = 24;
    let h = pts.slice(0, MAX).map((pt) => '<div class="red">• ' + esc(pointStr(pt)) + '</div>').join('');
    if (pts.length > MAX) h += '<div class="muted small">… and ' + (pts.length - MAX) + ' more</div>';
    return h;
  }
  function currentStage(fr) { return fr.kind === 'check' ? fr.stage : fr.stage; }

  // ------------------------------------------------------------------ timeline
  function go(i, animate) {
    if (!res) return;
    i = Math.max(0, Math.min(res.frames.length - 1, i));
    const prev = cur;
    cur = i;
    const fr = res.frames[cur];
    if (fr.kind === 'blowup' && (animate || i === prev + 1)) anim = { start: performance.now(), orbit: fr.orbit };
    else anim = null;
    updatePanel();
    dirty = true;
  }
  function togglePlay() { if (playing) stopPlay(); else startPlay(); }
  function startPlay(fromStart) {
    if (!res) return;
    if (fromStart !== true && cur >= res.frames.length - 1) go(0);
    playing = true; $('play').textContent = '❚❚';
    const step = () => {
      if (!playing) return;
      if (cur >= res.frames.length - 1) { stopPlay(); return; }
      go(cur + 1, true);
      const fr = res.frames[cur];
      playTimer = setTimeout(step, fr.kind === 'blowup' ? 1100 : 1600);
    };
    playTimer = setTimeout(step, 400);
  }
  function stopPlay() {
    const was = playing;
    playing = false; clearTimeout(playTimer); $('play').textContent = '▶';
    if (was && rec) finishRecording();
  }

  // ------------------------------------------------------------------ scene
  function visibleOrbits() {
    const fr = res.frames[cur];
    const n = fr.n;
    const vis = new Set();
    const idx = new Map(res.order.map((k, i) => [k, i]));
    for (const [rk, o] of res.orbits) if (o.members.every((m) => idx.get(m) < n)) vis.add(rk);
    return vis;
  }
  const ease = (t) => 1 - Math.pow(1 - t, 3);

  function sampleComp(c, g) {
    // part of the curve shown with growth g in [0,1] around ua
    const pts = [];
    const u0 = c.ua - g * c.ua, u1 = c.ua + g * (1 - c.ua);
    const n = 28;
    for (let i = 0; i <= n; i++) pts.push(BU.curvePoint(c, u0 + (u1 - u0) * i / n));
    return pts;
  }

  function buildScene(now) {
    if (!res || !lay) return;
    const fr = res.frames[cur];
    const vis = visibleOrbits();
    const lines = [], points = [], labels = [];
    hoverItems = [];
    let growth = 1, growing = null;
    if (anim) {
      growth = ease(Math.min(1, (now - anim.start) / 750));
      growing = anim.orbit;
      if (growth >= 1) anim = null;
    }
    // base: Spec Z_(p)
    let maxX = lay.bbox[2];
    for (const rk of vis) { const c = lay.comps.get(rk); if (c) { const e = BU.curvePoint(c, 1); maxX = Math.max(maxX, e[0]); } }
    lines.push({ pts: [[GEN_X - 0.6, BASE_Y], [maxX + 0.5, BASE_Y]], width: 1.5, color: TH.axis });
    points.push({ pos: [GEN_X, BASE_Y], size: 9, color: TH.dot, kind: 0 });
    points.push({ pos: [0, BASE_Y], size: 9, color: TH.dot, kind: 0 });
    labels.push({ pos: [GEN_X, BASE_Y], text: '(0)  generic point', dy: 16, align: 'center', color: TH.muted });
    labels.push({ pos: [0, BASE_Y], text: '(' + input.p + ')  closed point', dy: 16, align: 'center', color: TH.muted });
    labels.push({ pos: [maxX + 0.5, BASE_Y], text: 'Spec Z₍' + BU.subDigits(input.p) + '₎', dx: 8, color: TH.heading, font: 'italic 13px system-ui, sans-serif' });
    // generic fibre
    lines.push({ pts: [[GEN_X, FIB[0]], [GEN_X, FIB[1]]], width: 2.5, color: TH.gen });
    labels.push({ pos: [GEN_X, FIB[1]], text: 'P¹ over Q', dy: -30, align: 'center', color: TH.label, font: '13px system-ui, sans-serif' });
    const stageNow = fr.stage;
    labels.push({ pos: [0, FIB[1]], text: 'special fibre of X' + BU.subDigits(fr.kind === 'blowup' ? fr.stage - 1 : stageNow) + (fr.kind === 'blowup' ? ' (being blown up)' : ''), dy: -30, align: 'center', color: TH.label, font: '13px system-ui, sans-serif' });

    // components
    for (const rk of vis) {
      const c = lay.comps.get(rk); if (!c) continue;
      const o = res.orbits.get(rk);
      const g = rk === growing ? growth : 1;
      const pts = sampleComp(c, g);
      const isNew = (fr.kind === 'blowup' && rk === fr.orbit);
      const col = hex2rgb(stageColor(o.stage), 1);
      const width = Math.max(1.4, Math.min(3.2, 3.2 - c.depth * 0.3));
      const strands = Math.min(o.degree, 4);
      lines.push({ pts, width: strands > 1 ? Math.max(1.2, width * 0.6) : (isNew ? width + 1 : width), color: col, strands, gap: Math.max(1.2, width * 0.6) + 2.2 });
      hoverItems.push({ type: 'comp', rep: rk, pts });
      // node with parent
      if (c.parentRep && vis.has(c.parentRep)) points.push({ pos: c.X, size: Math.max(4, Math.min(7, c.L * R.scale * 0.05)), color: TH.node, kind: 1 });
      // label
      const end = BU.curvePoint(c, 1);
      labels.push({ pos: end, text: o.name, dx: c.depth === 0 ? 0 : 5, dy: c.depth === 0 ? -12 : -8, align: c.depth === 0 ? 'center' : 'left', color: stageColor(o.stage), minScale: 46 / c.L, font: '12px system-ui, sans-serif' });
    }
    // indeterminacy points
    let red = [], amber = [];
    if (fr.kind === 'check') red = groupPoints(fr.fails);
    if (fr.kind === 'blowup') {
      red = groupPoints(fr.pending).filter((pt) => pt.id !== fr.orbit);
      amber = groupPoints(fr.pending).filter((pt) => pt.id === fr.orbit);
    }
    const ptSize = (pt, big) => { const c = lay.comps.get(pt.comp); const s = c ? c.L * R.scale * 0.07 : big; return Math.max(5, Math.min(big, s)); };
    const placePt = (pt) => { const c = lay.comps.get(pt.comp); if (!c) return null; return BU.curvePoint(c, BU.uForDir(c, pt.id, pt.dir)); };
    for (const pt of red) {
      const pos = placePt(pt); if (!pos) continue;
      points.push({ pos, size: ptSize(pt, 13), color: hex2rgb(TH.red, 1), kind: 2 });
      hoverItems.push({ type: 'pt', pt, pos, red: true });
    }
    for (const pt of amber) {
      const pos = placePt(pt); if (!pos) continue;
      points.push({ pos, size: ptSize(pt, 15) * (1 - 0.5 * growth), color: hex2rgb(TH.amber, 1 - 0.6 * growth), kind: 0 });
      hoverItems.push({ type: 'pt', pt, pos, amber: true });
    }
    // sections
    const visKeys = new Set(res.order.slice(0, fr.kind === 'blowup' && growth < 1 ? fr.nBefore : fr.n));
    const secs = allSections();
    const used = [];
    for (const s of secs) {
      const pt = s.q === null ? { inf: true } : pointDigits(s.q);
      const h = hitOf(pt, visKeys); if (!h) continue;
      const P = BU.pointFor(res, h.from, h.dir);
      const pos = placePt(P); if (!pos) continue;
      let y0 = Math.max(FIB[0], Math.min(FIB[1], pos[1]));
      const sep = 16 / R.scale;
      while (used.some((u) => Math.abs(u - y0) < sep)) y0 += sep;
      used.push(y0);
      const col = TH.sec[s.kind] || TH.sec.user;
      const a = [GEN_X, y0], b = pos;
      // cubic Bezier leaving the generic fibre horizontally; it meets a
      // horizontal component from below (transversally) instead of running along it
      const tc = lay.comps.get(P.comp);
      const horiz = tc && Math.abs(tc.d[0]) > 0.5;
      const c1 = [a[0] + (b[0] - a[0]) * 0.5, a[1]];
      // a horizontal component is met diagonally from the lower left, a
      // vertical one horizontally: always transversal, never a loop
      const k = Math.min(1.0, 0.12 * Math.abs(b[0] - a[0]) + 0.15);
      const c2 = horiz ? [b[0] - k, b[1] - k] : [b[0] - 0.3 * (b[0] - a[0]), b[1]];
      const pts = [];
      for (let i = 0; i <= 40; i++) {
        const t = i / 40, u = 1 - t;
        pts.push([u * u * u * a[0] + 3 * u * u * t * c1[0] + 3 * u * t * t * c2[0] + t * t * t * b[0],
                  u * u * u * a[1] + 3 * u * u * t * c1[1] + 3 * u * t * t * c2[1] + t * t * t * b[1]]);
      }
      lines.push({ pts, width: 1.3, color: col });
      points.push({ pos: a, size: 7, color: [col[0], col[1], col[2], 1], kind: 0 });
      points.push({ pos: b, size: 6, color: [col[0], col[1], col[2], 1], kind: 0 });
      labels.push({ pos: a, text: 'z = ' + s.label, dx: -10, align: 'right', color: TH.secTxt[s.kind] || TH.secTxt.user });
      hoverItems.push({ type: 'sec', s, pt: P, pos: b });
    }
    R.setLines(lines); R.setPoints(points); R.setLabels(labels);
  }

  function sceneBBox() {
    const b = lay.bbox, H = b[3] - b[1];
    // room for the labels left of the generic fibre and below the base line
    return [GEN_X - Math.max(1.6, 0.06 * H), BASE_Y - Math.max(0.5, 0.03 * H), b[2] + Math.max(1.2, 0.05 * H), Math.max(b[3], FIB[1]) + Math.max(0.5, 0.03 * H)];
  }
  function zoomBy(f) {
    R.scale = Math.max(2, Math.min(1e6, R.scale * f));
    dirty = true;
  }

  // ------------------------------------------------------------------ export
  function fileBase() {
    const fr = res ? res.frames[cur] : null;
    const tag = (input ? input.src : 'f').replace(/[^0-9A-Za-z+\-]+/g, '_').replace(/^_+|_+$/g, '').slice(0, 40);
    return 'blowup_p' + (input ? input.p : '') + '_' + tag + (fr ? '_step' + (cur + 1) : '');
  }
  function download(blob, name) {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob); a.download = name;
    document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 4000);
  }
  // draw GL picture + text overlay onto one 2D canvas
  function composite(target) {
    const g = $('gl'), t = $('txt');
    if (target.width !== g.width || target.height !== g.height) { target.width = g.width; target.height = g.height; }
    const ctx = target.getContext('2d');
    ctx.fillStyle = 'rgb(' + TH.bg.map((x) => Math.round(x * 255)).join(',') + ')';
    ctx.fillRect(0, 0, target.width, target.height);
    ctx.drawImage(g, 0, 0); ctx.drawImage(t, 0, 0);
  }
  function savePNG() {
    if (!res) return;
    buildScene(performance.now()); R.draw(performance.now());
    const out = document.createElement('canvas');
    composite(out);
    out.toBlob((b) => download(b, fileBase() + '.png'), 'image/png');
  }
  function saveSVG() {
    if (!res) return;
    buildScene(performance.now());
    const svg = R.toSVG(performance.now());
    download(new Blob([svg], { type: 'image/svg+xml' }), fileBase() + '.svg');
  }
  let rec = null; // { recorder, chunks, canvas, mime }
  function pickMime() {
    const c = ['video/webm;codecs=vp9', 'video/webm;codecs=vp8', 'video/webm', 'video/mp4;codecs=avc1', 'video/mp4'];
    for (const m of c) if (window.MediaRecorder && MediaRecorder.isTypeSupported && MediaRecorder.isTypeSupported(m)) return m;
    return '';
  }
  function toggleRecord() { if (rec) finishRecording(); else startRecording(); }
  function startRecording() {
    if (!res) return;
    if (!window.MediaRecorder || !HTMLCanvasElement.prototype.captureStream) {
      alert('This browser cannot record canvas video (MediaRecorder is missing). Try Chrome, Firefox or a recent Safari.');
      return;
    }
    const canvas = document.createElement('canvas');
    composite(canvas);
    const mime = pickMime();
    let recorder;
    try { recorder = new MediaRecorder(canvas.captureStream(30), mime ? { mimeType: mime, videoBitsPerSecond: 8e6 } : undefined); }
    catch (e) { alert('Could not start recording: ' + e.message); return; }
    rec = { recorder, chunks: [], canvas, mime: recorder.mimeType || mime || 'video/webm' };
    recorder.ondataavailable = (e) => { if (e.data && e.data.size) rec.chunks.push(e.data); };
    recorder.onstop = () => {
      const ext = /mp4/.test(rec.mime) ? 'mp4' : 'webm';
      download(new Blob(rec.chunks, { type: rec.mime.split(';')[0] }), fileBase().replace(/_step\d+$/, '') + '_animation.' + ext);
      rec = null;
      $('recBtn').textContent = '● Rec'; $('recBtn').classList.remove('recording');
    };
    recorder.start(250);
    $('recBtn').textContent = '■ Stop'; $('recBtn').classList.add('recording');
    stopPlay();
    go(0);
    startPlay(true);
  }
  function finishRecording() {
    if (!rec || rec.stopping) return;
    rec.stopping = true;
    stopPlay();
    // keep the final picture on screen for a moment
    setTimeout(() => { if (rec) rec.recorder.stop(); }, 1200);
  }

  function fit() { if (!lay) return; R.resize(); R.fit(sceneBBox(), 50); dirty = true; }

  let lastT = 0;
  function loop(t) {
    requestAnimationFrame(loop);
    if (!R) return;
    if (dirty || anim) { buildScene(t); dirty = false; }
    R.draw(t);
    if (rec) composite(rec.canvas);
    lastT = t;
  }

  // ------------------------------------------------------------------ mouse
  function setupMouse() {
    const cv = $('gl');
    let drag = null;
    cv.addEventListener('mousedown', (e) => { drag = { x: e.clientX, y: e.clientY, c: R.center.slice() }; cv.classList.add('dragging'); });
    window.addEventListener('mouseup', () => { drag = null; cv.classList.remove('dragging'); });
    window.addEventListener('mousemove', (e) => {
      if (drag) {
        R.center = [drag.c[0] - (e.clientX - drag.x) / R.scale, drag.c[1] + (e.clientY - drag.y) / R.scale];
        dirty = true;
        $('tooltip').hidden = true;
        return;
      }
      if (e.target === cv) hover(e); else $('tooltip').hidden = true;
    });
    cv.addEventListener('wheel', (e) => {
      e.preventDefault();
      const r = cv.getBoundingClientRect();
      const sx = e.clientX - r.left, sy = e.clientY - r.top;
      const before = R.toWorld(sx, sy);
      const f = Math.exp(-e.deltaY * 0.0015);
      R.scale = Math.max(2, Math.min(1e6, R.scale * f));
      const after = R.toWorld(sx, sy);
      R.center = [R.center[0] + before[0] - after[0], R.center[1] + before[1] - after[1]];
      dirty = true;
    }, { passive: false });
    cv.addEventListener('dblclick', fit);
    cv.addEventListener('mouseleave', () => { $('tooltip').hidden = true; });
  }
  function hover(e) {
    if (!res) return;
    const cv = $('gl'), r = cv.getBoundingClientRect();
    const sx = e.clientX - r.left, sy = e.clientY - r.top;
    let best = null, bd = 11;
    for (const it of hoverItems) {
      if (it.type === 'comp') {
        for (let i = 0; i < it.pts.length - 1; i++) {
          const a = R.toScreen(it.pts[i]), b = R.toScreen(it.pts[i + 1]);
          const d = segDist(sx, sy, a, b);
          if (d < bd) { bd = d; best = it; }
        }
      } else {
        const a = R.toScreen(it.pos); const d = Math.hypot(a[0] - sx, a[1] - sy) - 4;
        if (d < bd) { bd = d; best = it; }
      }
    }
    const tt = $('tooltip');
    if (!best) { tt.hidden = true; return; }
    tt.innerHTML = tooltipHTML(best);
    tt.hidden = false;
    const w = tt.offsetWidth, h = tt.offsetHeight;
    let x = sx + 16, y = sy + 14;
    if (x + w > r.width - 6) x = sx - w - 12;
    if (y + h > r.height - 6) y = sy - h - 10;
    tt.style.left = x + 'px'; tt.style.top = y + 'px';
  }
  function segDist(px, py, a, b) {
    const dx = b[0] - a[0], dy = b[1] - a[1];
    const l2 = dx * dx + dy * dy || 1;
    let t = ((px - a[0]) * dx + (py - a[1]) * dy) / l2; t = Math.max(0, Math.min(1, t));
    return Math.hypot(px - a[0] - t * dx, py - a[1] - t * dy);
  }
  function tooltipHTML(it) {
    if (it.type === 'comp') {
      const o = res.orbits.get(it.rep);
      const v = res.info.get(o.rep).v;
      let h = '<b style="color:' + stageColor(o.stage) + '">' + o.name + '</b> ≅ P¹ over ' + fieldStr(o.degree) +
        '<br><span class="mono">' + esc(discStr(v)) + '</span>' +
        (o.degree > 1 ? '<br><span class="muted">one of ' + o.degree + ' Galois-conjugate discs</span>' : '') +
        '<br><span class="muted">' + (o.stage === 0 ? 'special fibre of P¹ over Z₍ₚ₎ (strict transform)' : 'exceptional curve, created for X' + BU.subDigits(o.stage)) + '</span>';
      const fm = frameMap(cur);
      if (fm) { const m = fm.fr.map.find((x) => x.orbit === it.rep); if (m) h += '<br>φ: ' + o.name + ' ' + locStr(m); }
      h += '<br><span class="muted small">local coordinate t = (z − a)/p' + (v.s === 0 ? '⁰' : supInt(v.s)) + '</span>';
      return h;
    }
    if (it.type === 'pt') {
      return (it.red ? '<b class="red">Point of indeterminacy</b>' : '<b class="amber">Being blown up</b>') + '<br>' + esc(pointStr(it.pt));
    }
    if (it.type === 'sec') {
      const kind = it.s.kind === 'rep' ? ' <span class="red">(repelling fixed point)</span>' : it.s.kind === 'fix' ? ' <span class="green">(fixed point)</span>' : '';
      return '<b>Section z = ' + esc(it.s.label) + '</b>' + kind + '<br>meets the special fibre at ' + esc(pointStr(it.pt));
    }
    return '';
  }

  window.addEventListener('DOMContentLoaded', init);
})();
