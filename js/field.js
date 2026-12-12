/* Finite fields F_q (q = p^m <= 65536), polynomials over F_q, and the ring
 * O[1/p] where O = Z[alpha]/(g) is the unramified extension of Z_(p) whose
 * residue field is F_q (g = monic lift of a primitive polynomial mod p). */
(function (G) {
  'use strict';
  const BU = G.BU;
  const MAXQ = 65536;

  class NeedExtension extends Error {
    constructor(e) { super('need extension of degree ' + e); this.e = e; }
  }

  // ---------------- F_q ----------------
  function makeField(p, m) {
    const q = Math.pow(p, m);
    if (q > MAXQ) throw new Error('Residue field F_' + p + '^' + m + ' is too large (limit ' + MAXQ + ' elements).');
    // elements are integers 0..q-1, base-p digits = coefficients in alpha
    const toVec = (a) => { const v = new Array(m); for (let i = 0; i < m; i++) { v[i] = a % p; a = (a - v[i]) / p; } return v; };
    const fromVec = (v) => { let a = 0; for (let i = m - 1; i >= 0; i--) a = a * p + v[i]; return a; };
    let gbar = null, exp = null, log = null;
    if (m === 1) {
      // find a primitive root mod p; alpha is irrelevant (O = Z_(p))
      exp = new Int32Array(Math.max(q - 1, 1)); log = new Int32Array(q);
      for (let g = 1; g < p; g++) {
        let x = 1, ord = 0;
        do { x = (x * g) % p; ord++; } while (x !== 1);
        if (ord === p - 1) { let y = 1; for (let i = 0; i < p - 1; i++) { exp[i] = y; y = (y * g) % p; } break; }
      }
      gbar = [0, 1];
    } else {
      // search monic degree-m polynomial for which x is primitive
      const c = new Array(m).fill(0);
      for (;;) {
        // increment candidate coefficients (lower ones), constant term nonzero
        let i = 0; while (i < m) { c[i]++; if (c[i] < p) break; c[i] = 0; i++; }
        if (i === m) throw new Error('no primitive polynomial found');
        if (c[0] === 0) continue;
        // multiply-by-x map on vectors modulo x^m + c_{m-1}x^{m-1} + ... + c_0
        const e = new Int32Array(q); let v = new Array(m).fill(0); v[0] = 1;
        let ok = true;
        for (let k = 0; k < q - 1; k++) {
          const a = fromVec(v); e[k] = a;
          if (k > 0 && a === 1) { ok = false; break; }
          const top = v[m - 1];
          for (let j = m - 1; j > 0; j--) v[j] = ((v[j - 1] - top * c[j]) % p + p) % p;
          v[0] = ((-top * c[0]) % p + p) % p;
        }
        if (ok && fromVec(v) === 1) { exp = e; gbar = c.concat([1]); break; }
      }
      log = new Int32Array(q);
    }
    for (let k = 0; k < q - 1; k++) log[exp[k]] = k;
    const add = p === 2 ? (a, b) => a ^ b : (a, b) => {
      let r = 0, mul = 1;
      while (a > 0 || b > 0) { const x = a % p, y = b % p; r += ((x + y) % p) * mul; a = (a - x) / p; b = (b - y) / p; mul *= p; }
      return r;
    };
    const neg = p === 2 ? (a) => a : (a) => {
      let r = 0, mul = 1;
      while (a > 0) { const x = a % p; r += ((p - x) % p) * mul; a = (a - x) / p; mul *= p; }
      return r;
    };
    const sub = (a, b) => add(a, neg(b));
    const mul = (a, b) => (a === 0 || b === 0 ? 0 : exp[(log[a] + log[b]) % (q - 1)]);
    const inv = (a) => { if (a === 0) throw new Error('inverse of 0'); return exp[(q - 1 - log[a]) % (q - 1)]; };
    const div = (a, b) => mul(a, inv(b));
    const frob = (a) => (a === 0 ? 0 : exp[(log[a] * p) % (q - 1)]);
    // degree over F_p of an element (size of its Frobenius orbit)
    const degree = (a) => { let d = 1, b = frob(a); while (b !== a) { b = frob(b); d++; } return d; };
    // Pretty name: 0, 1..p-1 for prime field, else a^k (a = primitive element)
    const name = (a) => {
      if (a < p) return String(a);
      return 'a' + (log[a] === 1 ? '' : supDigits(log[a]));
    };
    return { p, m, q, gbar, exp, log, add, sub, neg, mul, inv, div, frob, degree, toVec, fromVec, name };
  }
  const SUP = { '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹', '-': '⁻' };
  function supDigits(n) { return String(n).split('').map((c) => SUP[c] || c).join(''); }

  // ---------------- Polynomials over F_q (Int arrays, low first) ----------------
  function makeFPoly(F) {
    const trim = (a) => { let k = a.length; while (k > 0 && a[k - 1] === 0) k--; return a.slice(0, k); };
    const deg = (a) => a.length - 1;
    const add = (a, b) => { const n = Math.max(a.length, b.length), r = new Array(n); for (let i = 0; i < n; i++) r[i] = F.add(a[i] || 0, b[i] || 0); return trim(r); };
    const sub = (a, b) => { const n = Math.max(a.length, b.length), r = new Array(n); for (let i = 0; i < n; i++) r[i] = F.sub(a[i] || 0, b[i] || 0); return trim(r); };
    const scale = (a, c) => trim(a.map((x) => F.mul(x, c)));
    const mul = (a, b) => {
      if (!a.length || !b.length) return [];
      const r = new Array(a.length + b.length - 1).fill(0);
      for (let i = 0; i < a.length; i++) if (a[i]) for (let j = 0; j < b.length; j++) if (b[j]) r[i + j] = F.add(r[i + j], F.mul(a[i], b[j]));
      return trim(r);
    };
    const divmod = (a, b) => {
      b = trim(b); if (!b.length) throw new Error('division by zero poly');
      let r = trim(a.slice()); const qd = [];
      const il = F.inv(b[b.length - 1]);
      while (r.length >= b.length) {
        const k = r.length - b.length, c = F.mul(r[r.length - 1], il);
        qd[k] = c;
        for (let i = 0; i < b.length; i++) r[i + k] = F.sub(r[i + k], F.mul(c, b[i]));
        r = trim(r);
      }
      for (let i = 0; i < qd.length; i++) if (qd[i] === undefined) qd[i] = 0;
      return [trim(qd), r];
    };
    const monic = (a) => { a = trim(a); return a.length ? scale(a, F.inv(a[a.length - 1])) : a; };
    const gcd = (a, b) => { a = trim(a); b = trim(b); while (b.length) { const r = divmod(a, b)[1]; a = b; b = r; } return monic(a); };
    const evalAt = (a, x) => { let r = 0; for (let i = a.length - 1; i >= 0; i--) r = F.add(F.mul(r, x), a[i]); return r; };
    const mulmod = (a, b, md) => divmod(mul(a, b), md)[1];
    const powmod = (a, e, md) => { // e is a JS number
      let r = [1], b = divmod(a, md)[1];
      while (e > 0) { if (e & 1) r = mulmod(r, b, md); e = Math.floor(e / 2); if (e > 0) b = mulmod(b, b, md); }
      return r;
    };
    const equal = (a, b) => { a = trim(a); b = trim(b); if (a.length !== b.length) return false; for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false; return true; };

    // Distinct roots in F_q; throws NeedExtension if a has irreducible factors
    // of degree > 1 over F_q.
    function roots(a) {
      a = trim(a);
      if (a.length <= 1) return [];
      const rs = [];
      let rem = a;
      // brute force with fast evaluation
      for (let x = 0; x < F.q && rem.length > 1; x++) {
        if (evalAt(rem, x) === 0) {
          rs.push(x);
          const lin = [F.neg(x), 1];
          for (;;) { const [qq, rr] = divmod(rem, lin); if (rr.length) break; rem = qq; if (rem.length <= 1) break; }
        }
      }
      if (rem.length > 1) {
        // distinct degree factorization of the leftover (no linear factors)
        let cur = monic(rem), L = 1;
        let k = 1;
        while (cur.length > 1) {
          k++;
          // X <- X^q mod cur
          // compute t^{q^k} mod cur from scratch to stay correct when cur shrinks
          let Y = [0, 1];
          for (let i = 0; i < k; i++) Y = powmod(Y, F.q, cur);
          const g = gcd(cur, sub(Y, [0, 1]));
          if (g.length > 1) {
            L = lcm(L, k);
            while (true) { const gg = gcd(cur, g); if (gg.length <= 1) break; cur = divmod(cur, gg)[0]; }
          }
          if (k > 64) break;
        }
        throw new NeedExtension(L);
      }
      return rs;
    }
    return { trim, deg, add, sub, scale, mul, divmod, monic, gcd, evalAt, powmod, equal, roots };
  }
  function lcm(a, b) { const g = (x, y) => (y ? g(y, x % y) : x); return (a / g(a, b)) * b; }

  // ---------------- The ring O[1/p], O = Z[alpha]/(g) ----------------
  // An element is { c: BigInt[m], e: int } meaning p^e * sum c_j alpha^j with
  // not all c_j divisible by p; zero is { c: [0n..], e: 0, z: true }.
  function makeRing(F, PREC) {
    const p = BigInt(F.p), m = F.m;
    let gInt; // monic lift, low first, length m+1
    if (m === 1) gInt = [0n, 1n]; // unused when m = 1
    else gInt = F.gbar.map((x) => BigInt(x));
    const ZERO = () => ({ c: new Array(m).fill(0n), e: 0, z: true });
    function norm(c, e) {
      let allz = true; for (const x of c) if (x !== 0n) { allz = false; break; }
      if (allz) return { c, e: 0, z: true };
      for (;;) {
        let div = true; for (const x of c) if (x % p !== 0n) { div = false; break; }
        if (!div) break;
        c = c.map((x) => x / p); e++;
      }
      return { c, e, z: false };
    }
    const fromInt = (n) => norm([BigInt(n)].concat(new Array(m - 1).fill(0n)), 0);
    function reduceMod(r) { // r: BigInt array of length up to 2m-1 -> length m
      r = r.slice();
      for (let k = r.length - 1; k >= m; k--) {
        const t = r[k]; if (t === 0n) continue;
        for (let j = 0; j < m; j++) r[k - m + j] -= t * gInt[j];
        r[k] = 0n;
      }
      return r.slice(0, m).concat(new Array(Math.max(0, m - r.length)).fill(0n)).slice(0, m);
    }
    function mul(a, b) {
      if (a.z || b.z) return ZERO();
      if (m === 1) return norm([a.c[0] * b.c[0]], a.e + b.e);
      const r = new Array(2 * m - 1).fill(0n);
      for (let i = 0; i < m; i++) if (a.c[i]) for (let j = 0; j < m; j++) r[i + j] += a.c[i] * b.c[j];
      return norm(reduceMod(r), a.e + b.e);
    }
    function shiftUp(c, k) { if (k === 0) return c; const f = p ** BigInt(k); return c.map((x) => x * f); }
    function add(a, b) {
      if (a.z) return b; if (b.z) return a;
      const e = Math.min(a.e, b.e);
      const ca = shiftUp(a.c, a.e - e), cb = shiftUp(b.c, b.e - e);
      return norm(ca.map((x, i) => x + cb[i]), e);
    }
    const neg = (a) => (a.z ? a : { c: a.c.map((x) => -x), e: a.e, z: false });
    const sub = (a, b) => add(a, neg(b));
    const pmulk = (a, k) => (a.z ? a : { c: a.c, e: a.e + k, z: false });
    // reduction of an element of valuation >= 0 to F_q
    function residue(a) {
      if (a.z || a.e > 0) return 0;
      if (a.e < 0) throw new Error('residue of non-integral element');
      return F.fromVec(a.c.map((x) => Number(((x % p) + p) % p)));
    }
    // Teichmuller lifts modulo p^PREC, cached
    const PM = p ** BigInt(PREC);
    const modv = (c) => c.map((x) => ((x % PM) + PM) % PM);
    function mulModP(a, b) {
      if (m === 1) return [((a[0] * b[0]) % PM)];
      const r = new Array(2 * m - 1).fill(0n);
      for (let i = 0; i < m; i++) if (a[i]) for (let j = 0; j < m; j++) r[i + j] += a[i] * b[j];
      return modv(reduceMod(r));
    }
    function powModP(a, e) { let r = [1n].concat(new Array(m - 1).fill(0n)), b = a; while (e > 0n) { if (e & 1n) r = mulModP(r, b); e >>= 1n; if (e) b = mulModP(b, b); } return r; }
    const tcache = new Map();
    function teich(k) {
      if (k === 0) return ZERO();
      if (tcache.has(k)) return tcache.get(k);
      let x;
      if (m === 1) x = [BigInt(k)];
      else x = F.toVec(k).map((v) => BigInt(v));
      // x <- x^q repeatedly; each step gains one p-adic digit of precision
      const qq = BigInt(F.q);
      for (let i = 0; i < PREC; i++) x = powModP(x, qq);
      const r = norm(x, 0);
      tcache.set(k, r);
      return r;
    }
    function toString(a) {
      if (a.z) return '0';
      return 'p^' + a.e + '*(' + a.c.join(',') + ')';
    }
    return { p, m, PREC, ZERO, fromInt, mul, add, sub, neg, pmulk, residue, teich, norm, toString };
  }

  Object.assign(BU, { NeedExtension, makeField, makeFPoly, makeRing, supDigits, lcm, MAXQ });
})(typeof window !== 'undefined' ? window : globalThis);
