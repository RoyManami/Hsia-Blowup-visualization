/* Exact rational arithmetic, polynomials over Q, and a parser for rational
 * functions in z. Everything lives in the global namespace BU. */
(function (G) {
  'use strict';
  const BU = G.BU || (G.BU = {});

  // ---------- BigInt helpers ----------
  const babs = (a) => (a < 0n ? -a : a);
  function bgcd(a, b) {
    a = babs(a); b = babs(b);
    while (b) { const t = a % b; a = b; b = t; }
    return a;
  }
  // p-adic valuation of a nonzero BigInt
  function bval(a, p) {
    if (a === 0n) return Infinity;
    let v = 0; a = babs(a);
    while (a % p === 0n) { a /= p; v++; }
    return v;
  }
  function bmod(a, m) { const r = a % m; return r < 0n ? r + m : r; }
  function binvmod(a, m) {
    // inverse of a modulo m (gcd(a,m)=1)
    let [r0, r1] = [bmod(a, m), m];
    let [s0, s1] = [1n, 0n];
    while (r1) { const q = r0 / r1; [r0, r1] = [r1, r0 - q * r1]; [s0, s1] = [s1, s0 - q * s1]; }
    if (r0 !== 1n) throw new Error('not invertible');
    return bmod(s0, m);
  }

  // ---------- Rationals ----------
  function Q(n, d) {
    n = BigInt(n); d = d === undefined ? 1n : BigInt(d);
    if (d === 0n) throw new Error('division by zero');
    if (d < 0n) { n = -n; d = -d; }
    const g = bgcd(n, d);
    if (g > 1n) { n /= g; d /= g; }
    return { n, d };
  }
  const Qz = () => Q(0n), Q1 = () => Q(1n);
  const qadd = (a, b) => Q(a.n * b.d + b.n * a.d, a.d * b.d);
  const qsub = (a, b) => Q(a.n * b.d - b.n * a.d, a.d * b.d);
  const qmul = (a, b) => Q(a.n * b.n, a.d * b.d);
  const qdiv = (a, b) => { if (b.n === 0n) throw new Error('division by zero'); return Q(a.n * b.d, a.d * b.n); };
  const qneg = (a) => ({ n: -a.n, d: a.d });
  const qzero = (a) => a.n === 0n;
  const qeq = (a, b) => a.n === b.n && a.d === b.d;
  function qstr(a) { return a.d === 1n ? a.n.toString() : a.n.toString() + '/' + a.d.toString(); }
  function qval(a, p) { return a.n === 0n ? Infinity : bval(a.n, p) - bval(a.d, p); }

  // ---------- Polynomials over Q (arrays, low degree first) ----------
  function ptrim(a) { let k = a.length; while (k > 0 && qzero(a[k - 1])) k--; return a.slice(0, k); }
  const pdeg = (a) => a.length - 1; // -1 for zero
  function padd(a, b) {
    const n = Math.max(a.length, b.length), r = [];
    for (let i = 0; i < n; i++) r.push(qadd(a[i] || Qz(), b[i] || Qz()));
    return ptrim(r);
  }
  function pneg(a) { return a.map(qneg); }
  function psub(a, b) { return padd(a, pneg(b)); }
  function pmul(a, b) {
    if (!a.length || !b.length) return [];
    const r = new Array(a.length + b.length - 1).fill(null).map(Qz);
    for (let i = 0; i < a.length; i++) {
      if (qzero(a[i])) continue;
      for (let j = 0; j < b.length; j++) r[i + j] = qadd(r[i + j], qmul(a[i], b[j]));
    }
    return ptrim(r);
  }
  function pscale(a, c) { return ptrim(a.map((x) => qmul(x, c))); }
  function pdivmod(a, b) {
    b = ptrim(b); if (!b.length) throw new Error('poly division by zero');
    let r = ptrim(a.slice());
    const q = [];
    const lb = b[b.length - 1];
    while (r.length >= b.length) {
      const k = r.length - b.length;
      const c = qdiv(r[r.length - 1], lb);
      q[k] = c;
      for (let i = 0; i < b.length; i++) r[i + k] = qsub(r[i + k], qmul(c, b[i]));
      r = ptrim(r);
    }
    for (let i = 0; i < q.length; i++) if (!q[i]) q[i] = Qz();
    return [ptrim(q), r];
  }
  function pmonic(a) { a = ptrim(a); if (!a.length) return a; return pscale(a, qdiv(Q1(), a[a.length - 1])); }
  function pgcd(a, b) {
    a = ptrim(a); b = ptrim(b);
    while (b.length) { const r = pdivmod(a, b)[1]; a = b; b = r; }
    return pmonic(a);
  }
  function ppow(a, e) { let r = [Q1()]; for (let i = 0; i < e; i++) r = pmul(r, a); return r; }
  function peval(a, x) { let r = Qz(); for (let i = a.length - 1; i >= 0; i--) r = qadd(qmul(r, x), a[i]); return r; }
  function pderiv(a) { const r = []; for (let i = 1; i < a.length; i++) r.push(qmul(a[i], Q(i))); return ptrim(r); }

  // ---------- Rational functions ----------
  const rf = (num, den) => ({ num: ptrim(num), den: ptrim(den) });
  const rconst = (c) => rf([c], [Q1()]);
  const rz = () => rf([Qz(), Q1()], [Q1()]);
  const radd = (a, b) => rf(padd(pmul(a.num, b.den), pmul(b.num, a.den)), pmul(a.den, b.den));
  const rsub = (a, b) => rf(psub(pmul(a.num, b.den), pmul(b.num, a.den)), pmul(a.den, b.den));
  const rmul = (a, b) => rsimp(rf(pmul(a.num, b.num), pmul(a.den, b.den)));
  function rdiv(a, b) {
    if (!b.num.length) throw new Error('division by zero in f(z)');
    return rsimp(rf(pmul(a.num, b.den), pmul(a.den, b.num)));
  }
  function rsimp(a) {
    if (!a.num.length) return rf([], [Q1()]);
    const g = pgcd(a.num, a.den);
    let num = pdivmod(a.num, g)[0], den = pdivmod(a.den, g)[0];
    const l = den[den.length - 1];
    return rf(pscale(num, qdiv(Q1(), l)), pscale(den, qdiv(Q1(), l)));
  }
  function rpow(a, e) {
    if (e === 0) return rconst(Q1());
    if (e < 0) { a = rdiv(rconst(Q1()), a); e = -e; }
    let r = rconst(Q1());
    for (let i = 0; i < e; i++) r = rmul(r, a);
    return r;
  }

  // ---------- Parser ----------
  function tokenize(s) {
    const toks = [];
    let i = 0;
    s = s.replace(/\*\*/g, '^').replace(/[−–]/g, '-').replace(/·|×/g, '*');
    while (i < s.length) {
      const c = s[i];
      if (/\s/.test(c)) { i++; continue; }
      if (/[0-9.]/.test(c)) {
        let j = i; while (j < s.length && /[0-9.]/.test(s[j])) j++;
        toks.push({ t: 'num', v: s.slice(i, j) }); i = j; continue;
      }
      if (/[a-zA-Z]/.test(c)) {
        let j = i; while (j < s.length && /[a-zA-Z]/.test(s[j])) j++;
        const w = s.slice(i, j);
        // allow juxtaposed single letters like "pz" -> p*z
        for (const ch of w) toks.push({ t: 'id', v: ch });
        i = j; continue;
      }
      if ('+-*/^()'.includes(c)) { toks.push({ t: c }); i++; continue; }
      throw new Error("Unexpected character '" + c + "'");
    }
    return toks;
  }
  function parseNumber(str) {
    if ((str.match(/\./g) || []).length > 1) throw new Error('Bad number ' + str);
    if (str.includes('.')) {
      const [a, b] = str.split('.');
      const d = 10n ** BigInt(b.length);
      return Q(BigInt((a || '0') + b), d);
    }
    return Q(BigInt(str));
  }
  // Parses an expression in z (and the symbol p = the chosen prime) into a
  // reduced rational function over Q.
  function parseRF(src, prime) {
    const toks = tokenize(src);
    let k = 0;
    const peek = () => toks[k];
    const eat = (t) => { if (!toks[k] || toks[k].t !== t) throw new Error("Expected '" + t + "'"); return toks[k++]; };
    function expr() {
      let a = term();
      while (peek() && (peek().t === '+' || peek().t === '-')) {
        const op = toks[k++].t; const b = term();
        a = op === '+' ? rsimp(radd(a, b)) : rsimp(rsub(a, b));
      }
      return a;
    }
    const startsAtom = (tk) => tk && (tk.t === 'num' || tk.t === 'id' || tk.t === '(');
    function term() {
      let a = unary();
      for (;;) {
        const tk = peek();
        if (tk && (tk.t === '*' || tk.t === '/')) { k++; const b = unary(); a = tk.t === '*' ? rmul(a, b) : rdiv(a, b); }
        else if (startsAtom(tk)) { const b = power(); a = rmul(a, b); }
        else break;
      }
      return a;
    }
    function unary() {
      const tk = peek();
      if (tk && tk.t === '-') { k++; const a = unary(); return rf(pneg(a.num), a.den); }
      if (tk && tk.t === '+') { k++; return unary(); }
      return power();
    }
    function intExponent() {
      let sign = 1;
      while (peek() && (peek().t === '-' || peek().t === '+')) { if (toks[k++].t === '-') sign = -sign; }
      const tk = peek();
      let e;
      if (tk && tk.t === 'num') { k++; const q = parseNumber(tk.v); if (q.d !== 1n) throw new Error('Exponents must be integers'); e = q.n; }
      else if (tk && tk.t === '(') {
        k++; const r = expr(); eat(')');
        if (r.num.length > 1 || r.den.length !== 1) throw new Error('Exponents must be integer constants');
        const q = r.num.length ? qdiv(r.num[0], r.den[0]) : Qz();
        if (q.d !== 1n) throw new Error('Exponents must be integers');
        e = q.n;
      } else if (tk && tk.t === 'id' && tk.v === 'p') { k++; e = BigInt(prime); }
      else throw new Error('Bad exponent');
      e = Number(e) * sign;
      if (Math.abs(e) > 200) throw new Error('Exponent too large');
      return e;
    }
    function power() {
      const a = atom();
      if (peek() && peek().t === '^') { k++; return rpow(a, intExponent()); }
      return a;
    }
    function atom() {
      const tk = toks[k++];
      if (!tk) throw new Error('Unexpected end of input');
      if (tk.t === 'num') return rconst(parseNumber(tk.v));
      if (tk.t === 'id') {
        if (tk.v === 'z' || tk.v === 'x') return rz();
        if (tk.v === 'p') return rconst(Q(BigInt(prime)));
        throw new Error("Unknown symbol '" + tk.v + "' (use z for the variable, p for the prime)");
      }
      if (tk.t === '(') { const a = expr(); eat(')'); return a; }
      throw new Error("Unexpected '" + tk.t + "'");
    }
    const r = expr();
    if (k < toks.length) throw new Error("Unexpected '" + (toks[k].v || toks[k].t) + "'");
    return rsimp(r);
  }

  // Convert a reduced rational function to a coprime pair of integer
  // polynomials [F, G] with the gcd of all coefficients equal to 1.
  function toIntegerPair(r) {
    let L = 1n;
    for (const c of r.num.concat(r.den)) L = (L / bgcd(L, c.d)) * c.d;
    let F = r.num.map((c) => (c.n * L) / c.d);
    let Gp = r.den.map((c) => (c.n * L) / c.d);
    let g = 0n;
    for (const c of F.concat(Gp)) g = bgcd(g, c);
    if (g > 1n) { F = F.map((c) => c / g); Gp = Gp.map((c) => c / g); }
    return { F, G: Gp };
  }

  function polyStrInt(a, v) {
    v = v || 'z';
    const parts = [];
    for (let i = a.length - 1; i >= 0; i--) {
      const c = a[i];
      if (c === 0n) continue;
      const sgn = c < 0n ? '-' : '+';
      const ac = babs(c);
      let mon;
      if (i === 0) mon = ac.toString();
      else mon = (ac === 1n ? '' : ac.toString()) + v + (i > 1 ? '^' + i : '');
      parts.push([sgn, mon]);
    }
    if (!parts.length) return '0';
    let s = (parts[0][0] === '-' ? '-' : '') + parts[0][1];
    for (let i = 1; i < parts.length; i++) s += ' ' + parts[i][0] + ' ' + parts[i][1];
    return s;
  }

  // Rational roots of an integer polynomial (small coefficients only).
  function rationalRoots(a) {
    a = a.slice(); while (a.length && a[a.length - 1] === 0n) a.pop();
    const roots = [];
    let shift = 0; while (a.length && a[0] === 0n) { a.shift(); shift++; }
    if (shift > 0) roots.push(Q(0n));
    if (a.length <= 1) return { roots, complete: true };
    const lead = babs(a[a.length - 1]), cst = babs(a[0]);
    const LIM = 2000000n;
    if (lead > LIM || cst > LIM) return { roots, complete: false };
    const divs = (n) => { const r = []; for (let d = 1n; d * d <= n; d++) if (n % d === 0n) { r.push(d); if (d * d !== n) r.push(n / d); } return r; };
    const P = a.map((x) => Q(x));
    const seen = new Set();
    for (const num of divs(cst)) for (const den of divs(lead)) for (const s of [1n, -1n]) {
      const x = Q(s * num, den); const key = qstr(x);
      if (seen.has(key)) continue; seen.add(key);
      if (qzero(peval(P, x))) roots.push(x);
    }
    return { roots, complete: true };
  }

  Object.assign(BU, {
    bgcd, bval, bmod, binvmod, babs,
    Q, qadd, qsub, qmul, qdiv, qneg, qzero, qeq, qstr, qval,
    ptrim, pdeg, padd, psub, pmul, pdivmod, pgcd, peval, pderiv, pscale,
    parseRF, toIntegerPair, polyStrInt, rationalRoots,
  });
})(typeof window !== 'undefined' ? window : globalThis);
