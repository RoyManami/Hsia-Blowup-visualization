/* Minimal WebGL renderer: thick anti-aliased polylines (screen-space width),
 * round points (optionally pulsing), and a 2D overlay canvas for text. */
(function (G) {
  'use strict';
  const BU = G.BU;

  const LINE_VS = `
    attribute vec2 a_pos; attribute vec2 a_nrm; attribute float a_off; attribute float a_edge; attribute vec4 a_col;
    uniform vec2 u_center; uniform float u_scale; uniform vec2 u_res;
    varying vec4 v_col; varying float v_edge;
    void main() {
      vec2 px = (a_pos - u_center) * u_scale + a_nrm * a_off;
      gl_Position = vec4(px / (u_res * 0.5), 0.0, 1.0);
      v_col = a_col; v_edge = a_edge;
    }`;
  const LINE_FS = `
    precision mediump float;
    varying vec4 v_col; varying float v_edge;
    void main() {
      float a = 1.0 - smoothstep(0.55, 1.0, abs(v_edge));
      gl_FragColor = vec4(v_col.rgb, v_col.a * a);
    }`;
  const PT_VS = `
    attribute vec2 a_pos; attribute float a_size; attribute vec4 a_col; attribute float a_kind;
    uniform vec2 u_center; uniform float u_scale; uniform vec2 u_res; uniform float u_time; uniform float u_dpr;
    varying vec4 v_col; varying float v_kind;
    void main() {
      vec2 px = (a_pos - u_center) * u_scale;
      gl_Position = vec4(px / (u_res * 0.5), 0.0, 1.0);
      float s = a_size;
      if (a_kind > 1.5) s *= 1.0 + 0.35 * sin(u_time * 5.0);
      gl_PointSize = s * u_dpr;
      v_col = a_col; v_kind = a_kind;
    }`;
  const PT_FS = `
    precision mediump float;
    varying vec4 v_col; varying float v_kind;
    void main() {
      vec2 c = gl_PointCoord * 2.0 - 1.0;
      float r = length(c);
      float a = 1.0 - smoothstep(0.75, 1.0, r);
      if (v_kind > 0.5 && v_kind < 1.5) { a *= smoothstep(0.35, 0.55, r); }   // ring
      if (v_kind > 1.5) { a = max(a * 0.35, (1.0 - smoothstep(0.35, 0.55, r))); } // halo + core
      gl_FragColor = vec4(v_col.rgb, v_col.a * a);
    }`;

  function compile(gl, vs, fs) {
    const mk = (type, src) => {
      const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s);
      if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
      return s;
    };
    const p = gl.createProgram();
    gl.attachShader(p, mk(gl.VERTEX_SHADER, vs)); gl.attachShader(p, mk(gl.FRAGMENT_SHADER, fs));
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p));
    return p;
  }

  class Renderer {
    constructor(glCanvas, txtCanvas) {
      this.c = glCanvas; this.t = txtCanvas;
      const gl = glCanvas.getContext('webgl', { antialias: true, premultipliedAlpha: false, alpha: false, preserveDrawingBuffer: true });
      if (!gl) throw new Error('WebGL is not available in this browser.');
      this.gl = gl;
      this.ctx = txtCanvas.getContext('2d');
      this.lineProg = compile(gl, LINE_VS, LINE_FS);
      this.ptProg = compile(gl, PT_VS, PT_FS);
      this.lineBuf = gl.createBuffer(); this.ptBuf = gl.createBuffer();
      this.nLine = 0; this.nPt = 0;
      this.center = [0, 0]; this.scale = 60; this.dpr = 1;
      this.labels = [];
      this.bg = [0.055, 0.063, 0.086];
    }
    resize() {
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = this.c.clientWidth, h = this.c.clientHeight;
      this.dpr = dpr; this.w = w; this.h = h;
      for (const cv of [this.c, this.t]) {
        if (cv.width !== Math.round(w * dpr) || cv.height !== Math.round(h * dpr)) { cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr); }
      }
    }
    toScreen(p) { return [(p[0] - this.center[0]) * this.scale + this.w / 2, this.h / 2 - (p[1] - this.center[1]) * this.scale]; }
    toWorld(sx, sy) { return [(sx - this.w / 2) / this.scale + this.center[0], (this.h / 2 - sy) / this.scale + this.center[1]]; }
    fit(bb, pad) {
      pad = pad || 40;
      const w = Math.max(bb[2] - bb[0], 1e-3), h = Math.max(bb[3] - bb[1], 1e-3);
      this.scale = Math.min((this.w - 2 * pad) / w, (this.h - 2 * pad) / h);
      this.center = [(bb[0] + bb[2]) / 2, (bb[1] + bb[3]) / 2];
    }
    // lines: [{pts, width, color:[r,g,b,a], strands, gap}]
    setLines(lines) {
      this.lines = lines;
      const data = [];
      const push = (x, y, nx, ny, off, edge, c) => data.push(x, y, nx, ny, off, edge, c[0], c[1], c[2], c[3]);
      for (const ln of lines) {
        const P = ln.pts; if (P.length < 2) continue;
        const strands = ln.strands || 1, gap = ln.gap || 3.2;
        const N = [];
        for (let i = 0; i < P.length; i++) {
          const a = P[Math.max(i - 1, 0)], b = P[Math.min(i + 1, P.length - 1)];
          let dx = b[0] - a[0], dy = b[1] - a[1]; const l = Math.hypot(dx, dy) || 1; dx /= l; dy /= l;
          N.push([-dy, dx]);
        }
        const hw = ln.width / 2 + 1;
        for (let s = 0; s < strands; s++) {
          const o = (s - (strands - 1) / 2) * gap;
          for (let i = 0; i < P.length - 1; i++) {
            const p0 = P[i], p1 = P[i + 1], n0 = N[i], n1 = N[i + 1];
            const e = hw / (ln.width / 2 + 1);
            push(p0[0], p0[1], n0[0], n0[1], o - hw, -e, ln.color);
            push(p0[0], p0[1], n0[0], n0[1], o + hw, e, ln.color);
            push(p1[0], p1[1], n1[0], n1[1], o + hw, e, ln.color);
            push(p0[0], p0[1], n0[0], n0[1], o - hw, -e, ln.color);
            push(p1[0], p1[1], n1[0], n1[1], o + hw, e, ln.color);
            push(p1[0], p1[1], n1[0], n1[1], o - hw, -e, ln.color);
          }
        }
      }
      const gl = this.gl;
      gl.bindBuffer(gl.ARRAY_BUFFER, this.lineBuf);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(data), gl.DYNAMIC_DRAW);
      this.nLine = data.length / 10;
    }
    // points: [{pos, size, color, kind}] kind 0 disc, 1 ring, 2 pulsing
    setPoints(points) {
      this.points = points;
      const data = [];
      for (const p of points) data.push(p.pos[0], p.pos[1], p.size, p.color[0], p.color[1], p.color[2], p.color[3], p.kind || 0);
      const gl = this.gl;
      gl.bindBuffer(gl.ARRAY_BUFFER, this.ptBuf);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(data), gl.DYNAMIC_DRAW);
      this.nPt = data.length / 8;
    }
    setLabels(labels) { this.labels = labels; }
    draw(time) {
      this.resize();
      const gl = this.gl;
      gl.viewport(0, 0, this.c.width, this.c.height);
      gl.clearColor(this.bg[0], this.bg[1], this.bg[2], 1);
      gl.clear(gl.COLOR_BUFFER_BIT);
      gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);
      const setCommon = (prog) => {
        gl.uniform2f(gl.getUniformLocation(prog, 'u_center'), this.center[0], this.center[1]);
        gl.uniform1f(gl.getUniformLocation(prog, 'u_scale'), this.scale);
        gl.uniform2f(gl.getUniformLocation(prog, 'u_res'), this.w, this.h);
      };
      const attr = (prog, name, size, stride, off) => {
        const loc = gl.getAttribLocation(prog, name);
        if (loc < 0) return;
        gl.enableVertexAttribArray(loc);
        gl.vertexAttribPointer(loc, size, gl.FLOAT, false, stride * 4, off * 4);
      };
      if (this.nLine) {
        gl.useProgram(this.lineProg); setCommon(this.lineProg);
        gl.bindBuffer(gl.ARRAY_BUFFER, this.lineBuf);
        attr(this.lineProg, 'a_pos', 2, 10, 0); attr(this.lineProg, 'a_nrm', 2, 10, 2);
        attr(this.lineProg, 'a_off', 1, 10, 4); attr(this.lineProg, 'a_edge', 1, 10, 5); attr(this.lineProg, 'a_col', 4, 10, 6);
        gl.drawArrays(gl.TRIANGLES, 0, this.nLine);
      }
      if (this.nPt) {
        gl.useProgram(this.ptProg); setCommon(this.ptProg);
        gl.uniform1f(gl.getUniformLocation(this.ptProg, 'u_time'), time / 1000);
        gl.uniform1f(gl.getUniformLocation(this.ptProg, 'u_dpr'), this.dpr);
        gl.bindBuffer(gl.ARRAY_BUFFER, this.ptBuf);
        attr(this.ptProg, 'a_pos', 2, 8, 0); attr(this.ptProg, 'a_size', 1, 8, 2);
        attr(this.ptProg, 'a_col', 4, 8, 3); attr(this.ptProg, 'a_kind', 1, 8, 7);
        gl.drawArrays(gl.POINTS, 0, this.nPt);
      }
      // text
      const ctx = this.ctx;
      ctx.setTransform(this.dpr, 0, 0, this.dpr, 0, 0);
      ctx.clearRect(0, 0, this.w, this.h);
      ctx.textBaseline = 'middle';
      for (const lb of this.labels) {
        if (lb.minScale && this.scale < lb.minScale) continue;
        const [x, y] = this.toScreen(lb.pos);
        const sx = x + (lb.dx || 0), sy = y + (lb.dy || 0);
        if (sx < -200 || sx > this.w + 200 || sy < -50 || sy > this.h + 50) continue;
        ctx.font = lb.font || '12px system-ui, sans-serif';
        ctx.textAlign = lb.align || 'left';
        if (lb.bg) {
          const m = ctx.measureText(lb.text);
          const w = m.width + 8, h = 18;
          let bx = sx - 4; if (ctx.textAlign === 'center') bx = sx - w / 2; if (ctx.textAlign === 'right') bx = sx - w + 4;
          ctx.fillStyle = lb.bg; ctx.fillRect(bx, sy - h / 2, w, h);
        }
        ctx.fillStyle = lb.color || this.defaultLabel || '#2a3142';
        ctx.fillText(lb.text, sx, sy);
      }
    }
  }
  // Vector export of exactly what is on screen (current camera).
  Renderer.prototype.toSVG = function (time) {
    this.resize();
    const W = this.w, H = this.h, f = (x) => Math.round(x * 100) / 100;
    const rgb = (c) => 'rgb(' + Math.round(c[0] * 255) + ',' + Math.round(c[1] * 255) + ',' + Math.round(c[2] * 255) + ')';
    const escX = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
    const out = [];
    out.push('<svg xmlns="http://www.w3.org/2000/svg" width="' + W + '" height="' + H + '" viewBox="0 0 ' + W + ' ' + H + '">');
    out.push('<rect width="100%" height="100%" fill="' + rgb(this.bg) + '"/>');
    out.push('<g fill="none" stroke-linecap="round" stroke-linejoin="round">');
    for (const ln of this.lines || []) {
      const P = ln.pts; if (P.length < 2) continue;
      const strands = ln.strands || 1, gap = ln.gap || 3.2;
      const N = [];
      for (let i = 0; i < P.length; i++) {
        const a = P[Math.max(i - 1, 0)], b = P[Math.min(i + 1, P.length - 1)];
        let dx = b[0] - a[0], dy = b[1] - a[1]; const l = Math.hypot(dx, dy) || 1; N.push([-dy / l, dx / l]);
      }
      for (let s = 0; s < strands; s++) {
        const o = (s - (strands - 1) / 2) * gap;
        const pts = P.map((p, i) => { const q = this.toScreen(p); return f(q[0] + N[i][0] * o) + ',' + f(q[1] - N[i][1] * o); });
        out.push('<polyline points="' + pts.join(' ') + '" stroke="' + rgb(ln.color) + '"' + (ln.color[3] < 1 ? ' stroke-opacity="' + f(ln.color[3]) + '"' : '') + ' stroke-width="' + f(ln.width) + '"/>');
      }
    }
    out.push('</g><g>');
    for (const p of this.points || []) {
      const [x, y] = this.toScreen(p.pos);
      if (x < -50 || y < -50 || x > W + 50 || y > H + 50) continue;
      const r = p.size / 2, col = rgb(p.color), op = p.color[3] < 1 ? ' fill-opacity="' + f(p.color[3]) + '"' : '';
      if (p.kind === 1) out.push('<circle cx="' + f(x) + '" cy="' + f(y) + '" r="' + f(r * 0.65) + '" fill="none" stroke="' + col + '" stroke-width="' + f(r * 0.35) + '"/>');
      else if (p.kind === 2) {
        out.push('<circle cx="' + f(x) + '" cy="' + f(y) + '" r="' + f(r * 0.9) + '" fill="' + col + '" fill-opacity="0.3"/>');
        out.push('<circle cx="' + f(x) + '" cy="' + f(y) + '" r="' + f(r * 0.45) + '" fill="' + col + '"/>');
      } else out.push('<circle cx="' + f(x) + '" cy="' + f(y) + '" r="' + f(r * 0.9) + '" fill="' + col + '"' + op + '/>');
    }
    out.push('</g><g dominant-baseline="middle">');
    for (const lb of this.labels) {
      if (lb.minScale && this.scale < lb.minScale) continue;
      const [x, y] = this.toScreen(lb.pos);
      const sx = x + (lb.dx || 0), sy = y + (lb.dy || 0);
      if (sx < -200 || sx > W + 200 || sy < -50 || sy > H + 50) continue;
      const font = lb.font || '12px system-ui, sans-serif';
      const m = font.match(/(italic\s+)?(\d+)px\s+(.*)/);
      const anchor = lb.align === 'center' ? 'middle' : lb.align === 'right' ? 'end' : 'start';
      out.push('<text x="' + f(sx) + '" y="' + f(sy) + '" text-anchor="' + anchor + '" font-size="' + (m ? m[2] : 12) + '"' +
        (m && m[1] ? ' font-style="italic"' : '') + ' font-family="' + escX(m ? m[3] : 'sans-serif') + '" fill="' + escX(lb.color || this.defaultLabel || '#2a3142') + '">' + escX(lb.text) + '</text>');
    }
    out.push('</g></svg>');
    return out.join('\n');
  };

  BU.Renderer = Renderer;
})(typeof window !== 'undefined' ? window : globalThis);
