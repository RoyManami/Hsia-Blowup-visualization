/* Mumford-style layout of the special fibre: every component (a Frobenius
 * orbit of vertices) is a gently curved arc; a component crosses its parent
 * transversally, H-tree fashion, so the picture stays readable as it grows. */
(function (G) {
  'use strict';
  const BU = G.BU;

  function dirValue(d) { return d === BU.INF ? 1e9 : d; }

  // Closed point on a component <-> Frobenius orbit of the adjacent vertex u
  // in that direction. Returns { id, rep (component rep), dir (at rep) }.
  function pointFor(res, fromKey, d) {
    const dyn = res.dyn;
    const from = res.info.get(fromKey) ? res.info.get(fromKey).v : null;
    const fv = from || BU.makeVertex(0, []);
    const u = BU.neighbor(fv, d);
    const orb = dyn.orbit(u);
    const id = orb.map((w) => w.key).sort()[0];
    const compRep = res.orbitOf.get(fv.key);
    let best = null;
    for (const w of orb) {
      const par = BU.parentOf(w);
      if (par && par.key === compRep) {
        const dd = BU.dir(par, w);
        if (best === null || dirValue(dd) < dirValue(best)) best = dd;
      }
    }
    return { id, comp: compRep, dir: best === null ? d : best, degree: orb.length };
  }

  function computeLayout(res, extraPoints) {
    const comps = new Map();
    // children and slot points per component
    const slots = new Map(); // compRep -> Map(pointId -> dir)
    const ensure = (k) => { if (!slots.has(k)) slots.set(k, new Map()); return slots.get(k); };
    for (const [rk] of res.orbits) ensure(rk);
    const childOf = new Map();
    for (const [rk] of res.orbits) {
      const inf = res.info.get(rk);
      if (!inf.parent) continue;
      const pt = pointFor(res, inf.parent, inf.dirAtParent);
      ensure(pt.comp).set(pt.id, pt.dir);
      childOf.set(rk, pt);
    }
    for (const f of res.frames) {
      for (const list of [f.fails, f.pending]) if (list) for (const x of list) {
        const pt = pointFor(res, x.from, x.dir);
        ensure(pt.comp).set(pt.id, pt.dir);
      }
    }
    if (extraPoints) for (const pt of extraPoints) ensure(pt.comp).set(pt.id, pt.dir);

    // ---- bottom-up extents -------------------------------------------
    // Every component is a straight segment. Even depth: vertical (axis +y),
    // odd depth: horizontal (axis +x). A component starts DELTA before the
    // point where it crosses its parent and runs to len(c) along its axis.
    // Children (and marked points) sit at positions s_1 < s_2 < ... along it
    // and all extend to the same (+) side. Child h's whole subtree fits in
    //   along the parent's axis:   [s_h - DELTA, s_h + ext(h)]
    //   across the parent:         [-DELTA, len(h)]
    // so consecutive slots are separated by ext(h) + GAP with GAP > DELTA:
    // subtrees of siblings never meet and nothing crosses except a
    // component and its parent.
    const DELTA = 0.3, START = 0.8, GAP = 0.75, END = 0.6, LMIN = 1.8;
    const kids = new Map();
    for (const [ck, pt] of childOf) { if (!kids.has(pt.comp)) kids.set(pt.comp, []); kids.get(pt.comp).push(ck); }
    const childByPoint = new Map();
    for (const [ck, pt] of childOf) childByPoint.set(pt.id, ck);
    const rootRep = BU.GAUSS.key;
    const len = new Map(), ext = new Map(), slotS = new Map(), slotList = new Map();
    // post-order traversal without recursion (trees can be deep)
    const order = [], stack = [rootRep];
    while (stack.length) { const k = stack.pop(); order.push(k); for (const ch of kids.get(k) || []) stack.push(ch); }
    for (let i = order.length - 1; i >= 0; i--) {
      const k = order[i];
      const sl = Array.from((slots.get(k) || new Map()).entries())
        .sort((x, y) => dirValue(x[1]) - dirValue(y[1]) || (x[0] < y[0] ? -1 : 1));
      let s = START, e = 0;
      const pos = new Map(), list = [];
      sl.forEach(([id, d], j) => {
        if (j > 0) s += GAP;
        pos.set(id, s);
        list.push({ id, dir: d, s });
        const ch = childByPoint.get(id);
        if (ch !== undefined && (slots.get(k) || new Map()).has(id) && childOf.get(ch).comp === k) {
          s += ext.get(ch);
          e = Math.max(e, len.get(ch));
        }
      });
      len.set(k, Math.max(LMIN, s + END));
      ext.set(k, e);
      slotS.set(k, pos); slotList.set(k, list);
    }
    // ---- top-down placement ---------------------------------------------
    const mk = (rep, depth, X, d, parentRep) => {
      const Lfull = len.get(rep) + DELTA;
      const c = { rep, depth, X, d, L: Lfull, ua: DELTA / Lfull, b: 0, parentRep, len: len.get(rep), ext: ext.get(rep) };
      c.slotU = new Map();
      for (const [id, s] of slotS.get(rep)) c.slotU.set(id, (s + DELTA) / Lfull);
      c.slotList = slotList.get(rep).map((x) => ({ id: x.id, dir: x.dir, u: (x.s + DELTA) / Lfull }));
      c.ranges = [[c.ua, 1]];
      return c;
    };
    const root = mk(rootRep, 0, [0, 0], [0, 1], null);
    comps.set(rootRep, root);
    const queue = [root];
    while (queue.length) {
      const c = queue.shift();
      for (const ck of kids.get(c.rep) || []) {
        const pt = childOf.get(ck);
        const s = slotS.get(c.rep).get(pt.id);
        const X = [c.X[0] + s * c.d[0], c.X[1] + s * c.d[1]];
        const depth = c.depth + 1;
        const d = depth % 2 ? [1, 0] : [0, 1];
        const child = mk(ck, depth, X, d, c.rep);
        child.attachU = c.slotU.get(pt.id);
        comps.set(ck, child);
        queue.push(child);
      }
    }
    // bounding box of the special fibre
    let bb = [Infinity, Infinity, -Infinity, -Infinity];
    for (const [, c] of comps) for (const u of [0, 1]) {
      const q = curvePoint(c, u);
      bb = [Math.min(bb[0], q[0]), Math.min(bb[1], q[1]), Math.max(bb[2], q[0]), Math.max(bb[3], q[1])];
    }
    return { comps, root, bbox: bb, DELTA, pointFor: (fromKey, d) => pointFor(res, fromKey, d) };
  }

  function nrmOf(c) { return [-c.d[1], c.d[0]]; }
  function curvePoint(c, u) {
    const t = u - c.ua, n = nrmOf(c);
    return [c.X[0] + t * c.L * c.d[0] + c.b * c.L * t * t * n[0], c.X[1] + t * c.L * c.d[1] + c.b * c.L * t * t * n[1]];
  }
  function curveTangent(c, u) {
    const t = u - c.ua, n = nrmOf(c);
    const x = c.L * c.d[0] + 2 * c.b * c.L * t * n[0], y = c.L * c.d[1] + 2 * c.b * c.L * t * n[1];
    const l = Math.hypot(x, y); return [x / l, y / l];
  }
  // parameter for a direction on component c that may not have a slot
  function uForDir(c, id, d) {
    if (c.slotU.has(id)) return c.slotU.get(id);
    const v = dirValue(d);
    let lo = null, hi = null;
    for (const s of c.slotList) {
      const sv = dirValue(s.dir);
      if (sv <= v && (!lo || dirValue(lo.dir) <= sv)) lo = s;
      if (sv > v && (!hi || dirValue(hi.dir) > sv)) hi = s;
    }
    const a = lo ? lo.u : c.ua, b = hi ? hi.u : 1;
    return (a + b) / 2;
  }

  Object.assign(BU, { computeLayout, curvePoint, curveTangent, uForDir, pointFor });
})(typeof window !== 'undefined' ? window : globalThis);
