/* Hsia's sequence of blowing-ups (Compositio 100 (1996), section 3.2) for a
 * rational map phi on P^1 over Z_(p).
 *
 * Models. Every model X_i is obtained from X_0 = P^1_{Z_(p)} by blowing up
 * reduced closed points of special fibres, so it is regular with reduced,
 * normal-crossings special fibre. After base change to the maximal unramified
 * extension its special-fibre components correspond to a finite subtree S of
 * the Bruhat-Tits tree: the vertex zeta(a, r) is the closed disc
 * D(a, |p|^r), r in Z, a in Q_p^ur, with the Gauss point zeta(0, 0) = X_0's
 * special fibre. The components of X_i over Z_(p) are the Frobenius orbits of
 * S; an orbit of size d is a P^1 over F_{p^d}.
 *
 * A vertex is stored as { s, dg } where dg lists the nonzero Teichmuller
 * digits (pos, kappa), pos < s, of the centre a = sum [kappa] p^pos.
 *
 * Directions at zeta(a, r): kappa in F_q (the residue class a + p^r[kappa] +
 * p^{r+1}O) or 'inf'.
 *
 * Morphism test (smooth locus, as in Hsia): phi : X_S^sm -> X_T^sm is a
 * morphism iff for every vertex v of S and every free direction t at v (one
 * that contains no other vertex of S, i.e. a smooth closed point):
 *   - t is not a bad direction of phi at v (phi(B_t) = P^1), and
 *   - phi_*(t) is a free direction of T at phi(v) when phi(v) is in T, or
 *     phi_*(t) does not point towards T when phi(v) is not in T.
 * The points where this fails are the points of indeterminacy that get
 * blown up.
 */
(function (G) {
  'use strict';
  const BU = G.BU;

  const INF = 'inf';

  function makeVertex(s, dg) {
    dg = dg.filter((x) => x[1] !== 0).sort((a, b) => a[0] - b[0]);
    const key = s + '|' + dg.map((x) => x[0] + ':' + x[1]).join(',');
    return { s, dg, key };
  }
  const GAUSS = makeVertex(0, []);
  const digitAt = (v, pos) => { for (const [i, k] of v.dg) if (i === pos) return k; return 0; };

  // the vertex adjacent to v in direction d
  function neighbor(v, d) {
    if (d === INF) return makeVertex(v.s - 1, v.dg.filter((x) => x[0] < v.s - 1));
    return makeVertex(v.s + 1, d === 0 ? v.dg : v.dg.concat([[v.s, d]]));
  }
  // is the disc of u contained in the disc of v ?
  function contained(u, v) {
    if (u.s < v.s) return false;
    for (const [i, k] of v.dg) if (digitAt(u, i) !== k) return false;
    for (const [i, k] of u.dg) if (i < v.s && digitAt(v, i) !== k) return false;
    return true;
  }
  // direction at v containing u (u != v)
  function dir(v, u) {
    if (u.s > v.s && contained(u, v)) return digitAt(u, v.s);
    return INF;
  }
  // parent towards the Gauss point
  function parentOf(v) {
    if (v.key === GAUSS.key) return null;
    return neighbor(v, dir(v, GAUSS));
  }

  // A growing vertex set with adjacency. Order of insertion is kept so that
  // any earlier state is a prefix.
  class VSet {
    constructor() { this.order = []; this.map = new Map(); this.adj = new Map(); }
    has(k) { return this.map.has(k); }
    get size() { return this.order.length; }
    add(v, from) {
      if (this.map.has(v.key)) return;
      this.order.push(v.key); this.map.set(v.key, v); this.adj.set(v.key, new Set());
      if (from) { this.adj.get(v.key).add(from.key); this.adj.get(from.key).add(v.key); }
    }
  }
  // a frozen view: the first n vertices of a VSet
  function prefixView(S, n) {
    const keys = new Set(S.order.slice(0, n));
    return {
      has: (k) => keys.has(k),
      nonfree(v) {
        const r = new Set();
        for (const w of S.adj.get(v.key)) if (keys.has(w)) r.add(dir(v, S.map.get(w)));
        return r;
      },
      keys,
    };
  }

  function dirKey(d) { return d === INF ? 'inf' : String(d); }

  // ------------------------------------------------------------------
  class Dynamics {
    constructor(p, m, Fint, Gint, PREC) {
      this.p = p; this.m = m; this.PREC = PREC;
      this.F = BU.makeField(p, m);
      this.FP = BU.makeFPoly(this.F);
      this.R = BU.makeRing(this.F, PREC);
      this.D = Math.max(Fint.length, Gint.length) - 1;
      this.Fc = Fint.map((x) => this.R.fromInt(x));
      this.Gc = Gint.map((x) => this.R.fromInt(x));
      this.cache = new Map();
      this.preCache = new Map();
    }
    center(v) {
      let a = this.R.ZERO();
      for (const [i, k] of v.dg) a = this.R.add(a, this.R.pmulk(this.R.teich(k), i));
      return a;
    }
    // polynomial helpers over the ring
    pAdd(a, b) { const n = Math.max(a.length, b.length), r = []; for (let i = 0; i < n; i++) r.push(this.R.add(a[i] || this.R.ZERO(), b[i] || this.R.ZERO())); return r; }
    pMul(a, b) {
      const r = []; for (let i = 0; i < a.length + b.length - 1; i++) r.push(this.R.ZERO());
      for (let i = 0; i < a.length; i++) if (!a[i].z) for (let j = 0; j < b.length; j++) if (!b[j].z) r[i + j] = this.R.add(r[i + j], this.R.mul(a[i], b[j]));
      return r;
    }
    pScale(a, c) { return a.map((x) => this.R.mul(x, c)); }
    compose(coeffs, X) { // coeffs(X(t))
      let r = [this.R.ZERO()];
      for (let i = coeffs.length - 1; i >= 0; i--) r = this.pAdd(this.pMul(r, X), [coeffs[i]]);
      return r;
    }

    // Image of the type II point v, the reduction of phi at v and its bad
    // directions.
    image(v) {
      if (this.cache.has(v.key)) return this.cache.get(v.key);
      const R = this.R, FP = this.FP, F = this.F;
      const X = [this.center(v), R.pmulk(R.fromInt(1), v.s)];
      let P = this.compose(this.Fc, X), Q = this.compose(this.Gc, X);
      let s = 0, dg = new Map();
      let Pb, Qb;
      for (let iter = 0; ; iter++) {
        if (iter > 4 * this.PREC) throw new Error('image computation did not converge (precision)');
        // normalise
        let mv = Infinity;
        for (const c of P.concat(Q)) if (!c.z) mv = Math.min(mv, c.e);
        P = P.map((c) => R.pmulk(c, -mv)); Q = Q.map((c) => R.pmulk(c, -mv));
        Pb = FP.trim(P.map((c) => R.residue(c)));
        Qb = FP.trim(Q.map((c) => R.residue(c)));
        let kappa = null;
        if (!Qb.length) kappa = INF;
        else if (!Pb.length) kappa = 0;
        else if (Pb.length === Qb.length) {
          const lam = F.div(Pb[Pb.length - 1], Qb[Qb.length - 1]);
          if (FP.equal(Pb, FP.scale(Qb, lam))) kappa = lam;
        }
        if (kappa === null) break;
        if (kappa === INF) {
          const c = dg.get(s - 1) || 0; dg.delete(s - 1); s -= 1;
          // w <- p w + [c]
          P = this.pAdd(P.map((x) => R.pmulk(x, 1)), this.pScale(Q, R.teich(c)));
        } else {
          if (kappa !== 0) dg.set(s, kappa);
          // w <- (w - [kappa]) / p
          P = this.pAdd(P, this.pScale(Q, R.neg(R.teich(kappa))));
          Q = Q.map((x) => R.pmulk(x, 1));
          s += 1;
        }
      }
      const img = makeVertex(s, Array.from(dg.entries()));
      const H = FP.gcd(Pb, Qb);
      const P1 = FP.divmod(Pb, H)[0], Q1 = FP.divmod(Qb, H)[0];
      const multInf = this.D - Math.max(FP.deg(Pb), FP.deg(Qb));
      const bad = FP.roots(H).slice();
      if (multInf > 0) bad.push(INF);
      const localDeg = Math.max(FP.deg(P1), FP.deg(Q1));
      const res = { img, P1, Q1, bad, localDeg };
      this.cache.set(v.key, res);
      return res;
    }
    // directions at v mapping to direction kappa at phi(v)
    preimage(v, kappa) {
      const ck = v.key + '#' + dirKey(kappa);
      if (this.preCache.has(ck)) return this.preCache.get(ck);
      const { P1, Q1, localDeg } = this.image(v);
      const FP = this.FP;
      const Rp = kappa === INF ? Q1 : FP.sub(P1, FP.scale(Q1, kappa));
      const r = FP.roots(Rp).slice();
      if (FP.deg(Rp) < localDeg) r.push(INF);
      this.preCache.set(ck, r);
      return r;
    }
    // reduced map at v applied to a direction (for display)
    pushDir(v, t) {
      const { P1, Q1, localDeg } = this.image(v), FP = this.FP, F = this.F;
      if (t === INF) {
        const dp = FP.deg(P1), dq = FP.deg(Q1);
        if (dp > dq) return INF;
        if (dp < dq) return 0;
        return F.div(P1[dp], Q1[dq]);
      }
      const a = FP.evalAt(P1, t), b = FP.evalAt(Q1, t);
      if (b === 0) return INF;
      return F.div(a, b);
    }
    // Where does phi send the component v, relative to the target tree T?
    locate(x, T, Sfull) {
      if (T.has(x.key)) return { type: 'comp', key: x.key };
      let cur = GAUSS;
      for (;;) {
        const d = dir(cur, x);
        const nb = neighbor(cur, d);
        if (T.has(nb.key)) { cur = Sfull.map.get(nb.key) || nb; continue; }
        return { type: 'point', key: cur.key, dir: d };
      }
    }
    // Failing (indeterminacy) directions at v for phi : X_S^sm -> X_T^sm.
    failing(v, S, T) {
      const nfv = S.nonfree(v);
      const out = new Set();
      const { img, bad } = this.image(v);
      for (const t of bad) if (!nfv.has(t)) out.add(t);
      if (T.has(img.key)) {
        for (const kappa of T.nonfree(img)) for (const t of this.preimage(v, kappa)) if (!nfv.has(t)) out.add(t);
      } else {
        const k0 = dir(img, GAUSS);
        for (const t of this.preimage(v, k0)) if (!nfv.has(t)) out.add(t);
      }
      return Array.from(out);
    }
    frobV(v) { return makeVertex(v.s, v.dg.map(([i, k]) => [i, this.F.frob(k)])); }
    orbit(v) {
      const r = [v]; let w = this.frobV(v);
      while (w.key !== v.key) { r.push(w); w = this.frobV(w); }
      return r;
    }
  }

  // ------------------------------------------------------------------
  // Run the full algorithm. Returns a description of every frame.
  function runOnce(opts, m) {
    const { p, F: Fint, G: Gint, N, maxVerts, deadline } = opts;
    const dyn = new Dynamics(p, m, Fint, Gint, opts.PREC || 40);
    const S = new VSet();
    S.add(GAUSS, null);
    const frames = [];
    const stages = []; // stages[i] = number of vertices of X_i
    stages.push(1);
    const orbitOf = new Map(); // vertex key -> orbit id (rep key)
    const orbits = new Map(); // rep key -> { rep, members, degree, name, stage, parentRep, dirAtParent, center }
    let orbitCount = 0;
    function registerOrbit(memberVerts, stage, fromKey) {
      const members = memberVerts.slice().sort((a, b) => (a.key < b.key ? -1 : 1));
      const rep = members[0];
      const o = { rep: rep.key, members: members.map((x) => x.key), degree: members.length, name: 'E' + BU.subDigits(orbitCount++), stage, idx: orbitCount - 1 };
      for (const mm of members) orbitOf.set(mm.key, rep.key);
      orbits.set(rep.key, o);
      return o;
    }
    registerOrbit([GAUSS], 0);
    let status = null;
    const checkStage = (i) => {
      const view = prefixView(S, S.size);
      const fails = [];
      for (const k of S.order) {
        const v = S.map.get(k);
        for (const t of dyn.failing(v, view, view)) fails.push({ from: k, dir: t });
      }
      // map of components
      const map = [];
      for (const [rk, o] of orbits) {
        const v = S.map.get(rk);
        const im = dyn.image(v);
        const loc = dyn.locate(im.img, view, S);
        map.push({ orbit: rk, loc, img: im.img.key, localDeg: im.localDeg });
      }
      return { fails, map };
    };
    for (let i = 0; ; i++) {
      opts.progress.stage = i;
      const chk = checkStage(i);
      frames.push({ kind: 'check', stage: i, n: S.size, fails: chk.fails, map: chk.map });
      if (!chk.fails.length) { status = { done: true, k: i }; break; }
      if (i >= N) { status = { done: false, k: i, reason: 'N' }; break; }
      // resolve phi : X_{i+1} -> X_i
      opts.progress.stage = i + 1;
      const T = prefixView(S, S.size);
      const nT = S.size;
      let guard = 0;
      for (;;) {
        if (++guard > 100000) throw new Error('resolution did not terminate');
        const view = prefixView(S, S.size);
        const newV = new Map(); // new vertex key -> {v, from}
        for (const k of S.order) {
          const v = S.map.get(k);
          for (const t of dyn.failing(v, view, T)) {
            const u = neighbor(v, t);
            if (!S.has(u.key) && !newV.has(u.key)) newV.set(u.key, { v: u, from: v, dir: t });
          }
        }
        if (!newV.size) break;
        // group into Frobenius orbits
        const done = new Set();
        const keys = Array.from(newV.keys()).sort();
        for (const k of keys) {
          if (done.has(k)) continue;
          const orb = dyn.orbit(newV.get(k).v);
          const centers = [];
          for (const u of orb) {
            done.add(u.key);
            const rec = newV.get(u.key) || { v: u, from: parentOf(u), dir: dir(parentOf(u), u) };
            centers.push({ from: rec.from.key, dir: rec.dir, key: u.key });
          }
          if (S.size + orb.length > maxVerts) {
            status = { done: false, k: i, reason: 'cap' };
            frames.push({ kind: 'abort', stage: i + 1, n: S.size, reason: 'cap' });
            return finish();
          }
          if (Date.now() > deadline) {
            status = { done: false, k: i, reason: 'time' };
            frames.push({ kind: 'abort', stage: i + 1, n: S.size, reason: 'time' });
            return finish();
          }
          const nBefore = S.size;
          // pending indeterminacy points w.r.t. current target (for display)
          const pending = [];
          for (const [kk, rec] of newV) if (!S.has(kk)) pending.push({ from: rec.from.key, dir: rec.dir });
          for (const u of orb) S.add(u, newV.get(u.key) ? newV.get(u.key).from : parentOf(u));
          const o = registerOrbit(orb, i + 1);
          frames.push({ kind: 'blowup', stage: i + 1, nBefore, n: S.size, orbit: o.rep, centers, pending });
        }
      }
      stages.push(S.size);
      // display info for the morphism X_{i+1} -> X_i
      const view = prefixView(S, S.size);
      const map = [];
      for (const [rk] of orbits) {
        const im = dyn.image(S.map.get(rk));
        map.push({ orbit: rk, loc: dyn.locate(im.img, T, S), img: im.img.key, localDeg: im.localDeg });
      }
      frames.push({ kind: 'resolved', stage: i + 1, nT, n: S.size, map });
      void view;
    }
    return finish();

    function finish() {
      // attach tree structure for drawing
      const verts = S.order.map((k) => S.map.get(k));
      const info = new Map();
      for (const v of verts) {
        const par = parentOf(v);
        info.set(v.key, { v, parent: par ? par.key : null, dirAtParent: par ? dir(par, v) : null, orbit: orbitOf.get(v.key) });
      }
      return { m, q: dyn.F.q, field: dyn.F, dyn, frames, stages, status, verts, info, orbits, order: S.order.slice(), orbitOf };
    }
  }

  // Runs the algorithm, enlarging the residue field F_{p^m} whenever a closed
  // point of higher degree shows up. If the field would get too big, the run
  // is repeated with fewer stages and flagged.
  function run(opts) {
    let m = 1, N = opts.N, fieldLimit = null;
    const deadline = Date.now() + (opts.timeLimitMs || 30000);
    for (let attempt = 0; attempt < 40; attempt++) {
      const progress = { stage: 0 };
      try {
        const res = runOnce(Object.assign({}, opts, { deadline, N, progress }), m);
        if (fieldLimit && !res.status.done && res.status.reason === 'N') { res.status.reason = 'field'; res.status.fieldNeeded = fieldLimit; }
        return res;
      } catch (e) {
        if (e instanceof BU.NeedExtension) {
          const nm = m * e.e;
          if (Math.pow(opts.p, nm) > BU.MAXQ) {
            // stop one stage earlier, keep the current field
            fieldLimit = nm;
            N = Math.min(N, progress.stage - 1);
            if (N < 0) throw new Error('Already X_0 needs closed points with residue field F_' + opts.p + '^' + nm + ', beyond this app\'s limit of ' + BU.MAXQ + ' elements.');
            continue;
          }
          m = nm; continue;
        }
        throw e;
      }
    }
    throw new Error('too many field extensions');
  }

  // display helpers --------------------------------------------------
  const SUB = { '0': '₀', '1': '₁', '2': '₂', '3': '₃', '4': '₄', '5': '₅', '6': '₆', '7': '₇', '8': '₈', '9': '₉' };
  function subDigits(n) { return String(n).split('').map((c) => SUB[c] || c).join(''); }

  Object.assign(BU, { INF, GAUSS, makeVertex, neighbor, dir, parentOf, contained, digitAt, Dynamics, run, subDigits, VSet, prefixView });
})(typeof window !== 'undefined' ? window : globalThis);
