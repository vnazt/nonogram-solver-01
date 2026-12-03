import { readdirSync, readFileSync, mkdirSync, writeFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';
// v2 line solver: bitset DP over boundaries 0..L.
function makeLineSolver(L, clue) {
  const k = clue.length;
  const ALL = (1n << BigInt(L)) - 1n;
  const ALLB = (1n << BigInt(L + 1)) - 1n;
  const BITL = 1n << BigInt(L);
  const BITLm1 = L > 0 ? 1n << BigInt(L - 1) : 0n;
  const lenMask = clue.map((len) => (1n << BigInt(L - len + 1)) - 1n);
  function dilateR(X, notF) {
    let Y = X & ALLB;
    let G = (notF << 1n) & ALLB;
    let d = 1;
    while (d <= L && G !== 0n) {
      Y |= (Y << BigInt(d)) & G;
      G &= (G << BigInt(d)) & ALLB;
      d <<= 1;
    }
    return Y & ALLB;
  }
  function dilateL(X, notF) {
    let Y = X & ALLB;
    let G = notF;
    let d = 1;
    while (d <= L && G !== 0n) {
      Y |= (Y >> BigInt(d)) & G;
      G &= G >> BigInt(d);
      d <<= 1;
    }
    return Y & ALLB;
  }
  function validStarts(j, fm, em) {
    const len = clue[j];
    let X = em;
    let covered = 1;
    while (covered < len) {
      const step = Math.min(covered, len - covered);
      X |= X >> BigInt(step);
      covered += step;
    }
    let starts = ~X & ALL;
    starts &= lenMask[j];
    starts &= ~(fm >> BigInt(len));
    return starts & ALL;
  }
  function solve(fm, em) {
    const notF = ~fm & ALL;
    const unk = ~(fm | em) & ALL;
    if (k === 0) return fm === 0n ? { f: 0n, e: unk } : null;
    const A = new Array(k + 1);
    const Asep = new Array(k + 1);
    const DR = new Array(k + 1);
    const VS = new Array(k);
    A[0] = 1n;
    Asep[0] = 1n;
    for (let j = 0; j < k; j++) {
      const dr = dilateR(A[j], notF);
      DR[j] = dr;
      const vs = validStarts(j, fm, em);
      VS[j] = vs;
      const st = dr & vs;
      if (st === 0n) return null;
      const ends = st << BigInt(clue[j]);
      Asep[j + 1] = (ends << 1n) & ALLB;
      A[j + 1] = Asep[j + 1] | (ends & BITL);
    }
    DR[k] = dilateR(A[k], notF);
    if ((DR[k] & BITL) === 0n) return null;
    const C = new Array(k + 1);
    const SB = new Array(k);
    C[k] = dilateL(BITL, notF);
    for (let j = k - 1; j >= 0; j--) {
      let okB = C[j + 1] >> BigInt(clue[j] + 1);
      if ((C[j + 1] & BITL) !== 0n) okB |= 1n << BigInt(L - clue[j]);
      const sb = VS[j] & okB;
      SB[j] = sb;
      if (sb === 0n) return null;
      C[j] = dilateL(sb, notF);
    }
    if ((C[0] & 1n) === 0n) return null;
    let cover = 0n;
    for (let j = 0; j < k; j++) {
      const fs = (DR[j] & VS[j]) & SB[j];
      if (fs === 0n) return null;
      let cov = fs;
      let covered = 1;
      const len = clue[j];
      while (covered < len) {
        const step = Math.min(covered, len - covered);
        cov |= cov << BigInt(step);
        covered += step;
      }
      cover |= cov;
    }
    let eFeas = 0n;
    for (let j = 0; j <= k; j++) {
      let dr = DR[j] & ~BITL;
      const bitL = ((Asep[j] & BITL) !== 0n) || ((DR[j] & BITLm1) !== 0n && (notF & BITLm1) !== 0n) ? BITL : 0n;
      eFeas |= ((dr | bitL) & C[j]) >> 1n;
    }
    return { f: unk & ~eFeas & ALL, e: unk & ~cover & ALL };
  }
  function count(fm, em, cap = 1e12) {
    const fmBits = new Uint8Array(L);
    for (let t = 0; t < L; t++) fmBits[t] = Number((fm >> BigInt(t)) & 1n);
    let cnt = new Float64Array(L + 1);
    cnt[0] = 1;
    for (let j = 0; j < k; j++) {
      const vs = validStarts(j, fm, em);
      const reach = new Float64Array(L + 1);
      let run = 0;
      for (let s = 0; s <= L; s++) {
        if (s > 0 && fmBits[s - 1]) run = 0;
        run += cnt[s];
        reach[s] = run;
      }
      const next = new Float64Array(L + 1);
      let vsBits = vs;
      while (vsBits) {
        const b = vsBits & -vsBits;
        const s = b.toString(2).length - 1;
        if (reach[s] > 0) {
          const e = s + clue[j];
          next[e === L ? L : e + 1] += reach[s];
        }
        vsBits ^= b;
      }
      cnt = next;
    }
    let total = 0;
    let suffixF = false;
    for (let i = L; i >= 0; i--) {
      if (!suffixF && cnt[i] > 0) total += cnt[i];
      if (i > 0 && fmBits[i - 1]) suffixF = true;
    }
    return Math.min(total, cap);
  }
  return { solve, count };
}


const U = 0, F = 1, E = 2;
function parse(text) {
  const lines = text.trim().split('\n').map((s) => s.trim()).filter((s) => s.length);
  const [w, h] = lines[0].split(/\s+/).map(Number);
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(lines[1 + y].split(/\s+/).filter((x) => x !== '').map(Number).filter((n) => n > 0));
  for (let x = 0; x < w; x++) cols.push(lines[1 + h + x].split(/\s+/).filter((x) => x !== '').map(Number).filter((n) => n > 0));
  return { w, h, rows, cols };
}
function hashPuzzle(p) {
  let s = p.w + 'x' + p.h;
  for (const r of p.rows) s += '|' + r.join(',');
  for (const c of p.cols) s += '|' + c.join(',');
  let h1 = 2166136261;
  for (let i = 0; i < s.length; i++) { h1 ^= s.charCodeAt(i); h1 = Math.imul(h1, 16777619); }
  return h1 >>> 0;
}
function rngFrom(seed) {
  let a = seed >>> 0;
  return () => { a |= 0; a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
function verifyGrid(p, g) {
  const { w, h, rows, cols } = p;
  const clueOf = (arr) => { const c = []; let r = 0; for (const v of arr) { if (v === F) r++; else if (r) { c.push(r); r = 0; } } if (r) c.push(r); return c; };
  for (let y = 0; y < h; y++) { const c = clueOf(Array.from({ length: w }, (_, x) => g[y * w + x])); if (c.length !== rows[y].length || c.some((v, i) => v !== rows[y][i])) return false; }
  for (let x = 0; x < w; x++) { const c = clueOf(Array.from({ length: h }, (_, y) => g[y * w + x])); if (c.length !== cols[x].length || c.some((v, i) => v !== cols[x][i])) return false; }
  return true;
}

class Solver2 {
  constructor(p) {
    this.p = p;
    const { w, h, rows, cols } = p;
    this.n = w * h;
    this.g = new Int8Array(this.n);
    this.unknowns = this.n;
    this.trail = new Int32Array(this.n * 2);
    this.trailLen = 0;
    this.rowLS = rows.map((c) => makeLineSolver(w, c));
    this.colLS = cols.map((c) => makeLineSolver(h, c));
    this.rowFm = new Array(h).fill(0n); this.rowEm = new Array(h).fill(0n);
    this.colFm = new Array(w).fill(0n); this.colEm = new Array(w).fill(0n);
    this.cache = new Map();
    this.lineCache = Array.from({ length: w + h }, () => new Map());
    this.activity = new Float64Array(this.n);
    this.reasonLine = new Int32Array(this.n).fill(-1);
    this.depthOf = new Int32Array(this.n);
    this.trailPos = new Int32Array(this.n).fill(-1);
    this.minUnk = this.n;
    // BP messages: rowMsg[cell] = log-odds contribution of row line, colMsg likewise
    this.rowMsg = new Float64Array(this.n);
    this.colMsg = new Float64Array(this.n);
    this.bpDirty = new Set();
    this.bpDirtyFlag = new Uint8Array(w + h);
    this.bpDirtyList = [];
    this.bpBuf = {
      wt: new Float64Array(80), st: new Int8Array(80),
      fwd: new Float64Array(80 * 81), bwd: new Float64Array(80 * 81),
      wp: new Float64Array(81), ePre: new Int32Array(81), fPre: new Int32Array(81),
      reach: new Float64Array(81), startW: new Float64Array(81), marg: new Float64Array(80),
    };
    this.lineCnt = new Float64Array(w + h).fill(-1);
    this.lineCntKey = new Array(w + h).fill(null);
    this.rowVer = new Int32Array(h);
    this.colVer = new Int32Array(w);
  }
  setCell(cell, val, reason = -1, depth = 0) {
    const { w } = this.p;
    const x = cell % w, y = (cell / w) | 0;
    this.g[cell] = val;
    if (this._reasonCl) this._reasonCl[cell] = -1;
    this.unknowns--;
    this.trail[this.trailLen] = cell;
    this.trailPos[cell] = this.trailLen;
    this.trailLen++;
    this.reasonLine[cell] = reason;
    this.depthOf[cell] = depth;
    const bit = 1n << BigInt(x), bitY = 1n << BigInt(y);
    if (val === F) { this.rowFm[y] |= bit; this.colFm[x] |= bitY; } else { this.rowEm[y] |= bit; this.colEm[x] |= bitY; }
    if (!this._inTrial) {
      if (!this.bpDirtyFlag[y]) { this.bpDirtyFlag[y] = 1; this.bpDirtyList.push(y); }
      const cid = this.p.h + x;
      if (!this.bpDirtyFlag[cid]) { this.bpDirtyFlag[cid] = 1; this.bpDirtyList.push(cid); }
      this.rowVer[y]++; this.colVer[x]++;
    }
  }
  undoTo(mark) {
    const { w } = this.p;
    while (this.trailLen > mark) {
      const cell = this.trail[--this.trailLen];
      const x = cell % w, y = (cell / w) | 0;
      const bit = 1n << BigInt(x), bitY = 1n << BigInt(y);
      if (this.g[cell] === F) { this.rowFm[y] &= ~bit; this.colFm[x] &= ~bitY; } else { this.rowEm[y] &= ~bit; this.colEm[x] &= ~bitY; }
      this.g[cell] = U;
      this.unknowns++;
      this.trailPos[cell] = -1;
    }
  }
  lineSolve(id, work) {
    const { w, h } = this.p;
    const isRow = id < h;
    const fm = isRow ? this.rowFm[id] : this.colFm[id - h];
    const em = isRow ? this.rowEm[id] : this.colEm[id - h];
    if (this._lastFm?.[id] === fm && this._lastEm[id] === em) { work.cost += 1; return this._lastR[id]; }
    const key = (fm << 72n) | em;
    const lc = this.lineCache[id];
    let r = lc.get(key); (this.stats ??= {solves:0,hits:0,trials:0}); if (r !== undefined) this.stats.hits++; else this.stats.solves++;
    if (r === undefined) {
      work.cost += 10;
      r = (isRow ? this.rowLS[id] : this.colLS[id - h]).solve(fm, em);
      if (lc.size > 200000) lc.clear();
      lc.set(key, r);
    } else work.cost += 1;
    (this._lastFm ??= new Array(this.p.w + this.p.h))[id] = fm;
    (this._lastEm ??= new Array(this.p.w + this.p.h))[id] = em;
    (this._lastR ??= new Array(this.p.w + this.p.h))[id] = r;
    return r;
  }
  // propagate from seed line ids; returns 'solved'|'contradiction'|'stuck'; sets this.conflictLine
  propagate(work, seeds, depth = 0, capCost = Infinity) {
    const { w, h } = this.p;
    const inQ = this._inQ ?? (this._inQ = new Uint8Array(w + h));
    const q = this._q ?? (this._q = []);
    q.length = 0;
    for (const s of seeds) if (!inQ[s]) { inQ[s] = 1; q.push(s); }
    let qi = 0;
    const done = (r) => { for (let i = qi; i < q.length; i++) inQ[q[i]] = 0; return r; };
    while (qi < q.length) {
      if (work.cost > work.limit) return done('stuck');
      if (work.cost > capCost) return done('capped');
      const id = q[qi++];
      inQ[id] = 0;
      const r = this.lineSolve(id, work);
      if (r === null) { this.conflictLine = id; return done('contradiction'); }
      if (r.f === 0n && r.e === 0n) continue;
      const isRow = id < h, idx = isRow ? id : id - h;
      let m = r.f;
      while (m) { const b = m & -m; const t = bitIdx(b); const cell = isRow ? idx * w + t : t * w + idx; this.setCell(cell, F, id, depth); const nid = isRow ? h + t : t; if (!inQ[nid]) { inQ[nid] = 1; q.push(nid); } m ^= b; }
      m = r.e;
      while (m) { const b = m & -m; const t = bitIdx(b); const cell = isRow ? idx * w + t : t * w + idx; this.setCell(cell, E, id, depth); const nid = isRow ? h + t : t; if (!inQ[nid]) { inQ[nid] = 1; q.push(nid); } m ^= b; }
      if (this.unknowns === 0) return done('solved');
    }
    return this.unknowns === 0 ? 'solved' : 'stuck';
  }
  allSeeds() { const a = []; for (let i = 0; i < this.p.w + this.p.h; i++) a.push(i); return a; }
  markAllDirty() { for (let i = 0; i < this.p.w + this.p.h; i++) if (!this.bpDirtyFlag[i]) { this.bpDirtyFlag[i] = 1; this.bpDirtyList.push(i); } }
  // ---- BP: weighted line marginals (log-domain forward-backward over run automaton) ----
  lineMarginals(id, work) {
    const { w, h, rows, cols } = this.p;
    const isRow = id < h, idx = isRow ? id : id - h;
    const L = isRow ? w : h;
    const clue = isRow ? rows[idx] : cols[idx];
    const k = clue.length;
    work.cost += 60;
    // gather line cells + priors (perpendicular message) + known states
    const B = this.bpBuf;
    const wt = B.wt, st = B.st;
    for (let t = 0; t < L; t++) {
      const cell = isRow ? idx * w + t : t * w + idx;
      st[t] = this.g[cell];
      wt[t] = isRow ? this.colMsg[cell] : this.rowMsg[cell];
    }
    const NEG = -1e18;
    const lse = (a, b) => { if (a === NEG) return b; if (b === NEG) return a; const d = a - b; if (d > 20) return a; if (d < -20) return b; const m = a > b ? a : b; return m + Math.log1p(Math.exp(-Math.abs(d))); };
    const W = L + 1;
    const fwd = B.fwd, bwd = B.bwd;
    fwd.fill(NEG, 0, (k + 1) * W); bwd.fill(NEG, 0, (k + 1) * W);
    const wp = B.wp, ePre = B.ePre, fPre = B.fPre;
    for (let i = 0; i < L; i++) { wp[i + 1] = wp[i] + wt[i]; ePre[i + 1] = ePre[i] + (st[i] === E ? 1 : 0); fPre[i + 1] = fPre[i] + (st[i] === F ? 1 : 0); }
    // fwd[j*W+i]: log weight of placements of first j runs within [0,i), boundary at i (cell i-1 sep or i=0 handled: boundary means run j-1 ended at <=i-1 with separator... define fwd over "processed i cells, j runs done, cell i-1 is separator (or i==0) OR i==L with run ending at L"
    // Use boundary semantics matching linesolver: boundary i after j runs: run j-1 ended at e, boundary = e+1 (sep at e) or e==L->L. Weight of separators: cells that are E in placement contribute 0 (prior only counts F cells via wt). Placement weight = sum of wt over F cells.
    fwd[0] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      // reach[i]: log weight to reach boundary i before run j (i can be start): propagate fwd[j] right through non-F cells
      const reach = B.reach;
      reach.fill(NEG, 0, L + 1);
      let cur = NEG;
      for (let i = 0; i <= L; i++) {
        cur = lse(cur, fwd[j * W + i]);
        reach[i] = cur;
        if (i < L && st[i] === F) cur = NEG; // cannot skip an F cell as separator... boundary i+1 requires cell i sep: if cell i is F-known, run must cover it; skipping blocked. But reach[i] for start i uses cells [.., i) seps: after computing reach[i], if st[i]===F then reach[i+1] cannot come from skipping i.
      }
      for (let s = 0; s + len <= L; s++) {
        if (reach[s] === NEG) continue;
        if (ePre[s + len] - ePre[s] > 0) continue;
        const e = s + len;
        if (e < L && st[e] === F) continue;
        const b = e === L ? L : e + 1;
        fwd[(j + 1) * W + b] = lse(fwd[(j + 1) * W + b], reach[s] + (wp[e] - wp[s]));
      }
    }
    // total: boundary i after k runs with tail [i,L) non-F
    let logZ = NEG;
    for (let i = 0; i <= L; i++) if (fwd[k * W + i] !== NEG && fPre[L] - fPre[i] === 0) logZ = lse(logZ, fwd[k * W + i]);
    if (logZ === NEG) return false;
    // bwd[j*W+i]: log weight of placing runs j..k-1 within [i, L), boundary i (cell i-1 sep or i==0)
    for (let i = 0; i <= L; i++) if (fPre[L] - fPre[i] === 0) bwd[k * W + i] = 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      // suf[i]: log weight for run j starting at >=i (cells [i,s) sep): propagate bwd-start right-to-left
      // startW[s]: run j at s then boundary e+1 (or L): weight = (wp[e]-wp[s]) + bwd[j+1][b]
      const startW = B.startW;
      startW.fill(NEG, 0, L + 1);
      for (let s = 0; s + len <= L; s++) {
        if (ePre[s + len] - ePre[s] > 0) continue;
        const e = s + len;
        if (e < L && st[e] === F) continue;
        const b = e === L ? L : e + 1;
        if (bwd[(j + 1) * W + b] === NEG) continue;
        startW[s] = (wp[e] - wp[s]) + bwd[(j + 1) * W + b];
      }
      let cur = NEG;
      for (let i = L; i >= 0; i--) {
        cur = lse(cur, startW[i]);
        bwd[j * W + i] = cur;
        if (i > 0 && st[i - 1] === F) cur = NEG; // boundary i-1 requires cell i-1 sep... moving left: bwd[j][i-1] can use starts >= i-1; skip cell i-1 as sep requires st[i-1] not F: if F, starts must be <= i-1 covering it: startW[i-1] already lse'd at i-1 iteration before reset? order: at i, cur includes startW[i]; for i-1 we lse startW[i-1] then set. Reset after setting bwd[j][i] when st[i-1]===F prevents starts > i-1 (which would need cell i-1 sep). Correct.
      }
    }
    // marginals: P(cell t = F) ∝ sum over runs j and starts s<=t<s+len of exp(reach_j[s] + (wp[e]-wp[s]) + bwd[j+1][b] - logZ)
    const marg = B.marg;
    marg.fill(0, 0, L);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const reach = B.reach;
      reach.fill(NEG, 0, L + 1);
      let cur = NEG;
      for (let i = 0; i <= L; i++) { cur = lse(cur, fwd[j * W + i]); reach[i] = cur; if (i < L && st[i] === F) cur = NEG; }
      for (let s = 0; s + len <= L; s++) {
        if (reach[s] === NEG || ePre[s + len] - ePre[s] > 0) continue;
        const e = s + len;
        if (e < L && st[e] === F) continue;
        const b = e === L ? L : e + 1;
        if (bwd[(j + 1) * W + b] === NEG) continue;
        const pw = Math.exp(reach[s] + (wp[e] - wp[s]) + bwd[(j + 1) * W + b] - logZ);
        for (let t = s; t < e; t++) marg[t] += pw;
      }
    }
    // write messages: msg = log(marg/(1-marg)) - wt (extrinsic), damped by caller
    for (let t = 0; t < L; t++) {
      if (st[t] !== U) continue;
      const cell = isRow ? idx * w + t : t * w + idx;
      const m = Math.min(0.999999, Math.max(1e-6, marg[t]));
      const extrinsic = Math.log(m / (1 - m)) - wt[t];
      const arr = isRow ? this.rowMsg : this.colMsg;
      const old = arr[cell];
      const nv = old + 0.5 * (extrinsic - old);
      arr[cell] = nv;
      if (Math.abs(nv - old) > 0.05) { const pid = isRow ? h + t : t; if (!this.bpDirtyFlag[pid]) { this.bpDirtyFlag[pid] = 1; this.bpDirtyList.push(pid); } }
    }
    return true;
  }
  bpRun(work, maxRounds) {
    const { w, h } = this.p;
    for (let r = 0; r < maxRounds; r++) {
      if (work.cost > work.limit) return false;
      const lines = r === 0 ? this.allSeeds() : this.bpDirtyList.splice(0);
      for (const id of lines) this.bpDirtyFlag[id] = 0;
      if (!lines.length) break;
      for (const id of lines) if (!this.lineMarginals(id, work)) return false;
    }
    return true;
  }
  belief(cell) { return this.rowMsg[cell] + this.colMsg[cell]; }
  lineCount(id, work) {
    const { h } = this.p;
    const isRow = id < h;
    const fm = isRow ? this.rowFm[id] : this.colFm[id - h];
    const em = isRow ? this.rowEm[id] : this.colEm[id - h];
    const key = (fm << 72n) | em;
    if (this.lineCntKey[id] === key) return this.lineCnt[id];
    work.cost += 20;
    const c = (isRow ? this.rowLS[id] : this.colLS[id - h]).count(fm, em);
    this.lineCntKey[id] = key;
    this.lineCnt[id] = c;
    return c;
  }
}
function bitIdx(b) { let i = 0; while (b > 1n) { b >>= 1n; i++; } return i; }

// ---- search v2: decimation + core probing/placement DFS ----
Solver2.prototype.trial = function (cell, val, work, depth) { (this.stats ??= {solves:0,hits:0,trials:0}).trials++;
  const { w, h } = this.p;
  const mark = this.trailLen;
  const c0 = work.cost;
  this._inTrial = true;
  this.setCell(cell, val, -2, depth);
  const st = this.propagate(work, [(cell / w) | 0, h + (cell % w)], depth, c0 + (this._trialCap ?? 500));
  const settled = [];
  for (let i = mark + 1; i < this.trailLen; i++) { const c = this.trail[i]; settled.push([c, this.g[c]]); }
  this.undoTo(mark);
  this._inTrial = false;
  return { status: st === 'capped' ? 'stuck' : st, settled };
};
Solver2.prototype.rowUnkCount = function (y) { const { w } = this.p; let c = 0; for (let x = 0; x < w; x++) if (this.g[y * w + x] === U) c++; return c; };
Solver2.prototype.colUnkCount = function (x) { const { w, h } = this.p; let c = 0; for (let y = 0; y < h; y++) if (this.g[y * w + x] === U) c++; return c; };
// enumerate placements of a line (arrays of F positions bitmask BigInt), ordered by BP weight desc, cap n
Solver2.prototype.placements = function (id, capN, work) {
  const { w, h, rows, cols } = this.p;
  const isRow = id < h, idx = isRow ? id : id - h;
  const L = isRow ? w : h;
  const clue = isRow ? rows[idx] : cols[idx];
  const fm = isRow ? this.rowFm[idx] : this.colFm[idx];
  const em = isRow ? this.rowEm[idx] : this.colEm[idx];
  const wt = new Float64Array(L);
  for (let t = 0; t < L; t++) { const cell = isRow ? idx * w + t : t * w + idx; wt[t] = this.belief(cell); }
  const out = [];
  const k = clue.length;
  const rec = (pos, j, mask, weight) => {
    if (out.length >= capN * 4) return;
    work.cost += 2;
    if (j === k) {
      if ((fm >> BigInt(pos)) === 0n) out.push([weight, mask]);
      return;
    }
    const len = clue[j];
    for (let s = pos; s + len <= L; s++) {
      if (s > pos && ((fm >> BigInt(s - 1)) & 1n)) break;
      let ok = true, wsum = 0;
      for (let t = s; t < s + len; t++) { if ((em >> BigInt(t)) & 1n) { ok = false; break; } wsum += wt[t]; }
      if (!ok) continue;
      if (s + len < L && ((fm >> BigInt(s + len)) & 1n)) continue;
      rec(s + len + 1, j + 1, mask | (((1n << BigInt(len)) - 1n) << BigInt(s)), weight + wsum);
    }
  };
  rec(0, 0, 0n, 0);
  out.sort((a, b) => b[0] - a[0]);
  return out.slice(0, capN).map((x) => x[1]);
};
// probing to fixpoint at current state; returns 'solved'|'contradiction'|'stuck'; fills gains
Solver2.prototype.probeFixpoint = function (work, depth, maxProbes, allCells = false) {
  const { w, h } = this.p;
  if (!this.gainF) { this.gainF = new Int32Array(this.n); this.gainE = new Int32Array(this.n); this.probedAt = new Int32Array(this.n).fill(-1); }
  let probes = 0;
  while (probes < maxProbes) {
    let cand;
    if (allCells) {
      if (!this.probedRV) { this.probedRV = new Int32Array(this.n).fill(-1); this.probedCV = new Int32Array(this.n).fill(-1); }
      cand = [];
      for (let c = 0; c < this.n; c++) {
        if (this.g[c] !== U) continue;
        const x = c % w, y = (c / w) | 0;
        if (this.probedRV[c] === this.rowVer[y] && this.probedCV[c] === this.colVer[x]) continue;
        cand.push(c);
      }
      const keyed = cand.map((c) => [Math.min(this.lineCount((c / w) | 0, work), this.lineCount(h + (c % w), work)), Math.abs(this.belief(c)), c]);
      keyed.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      cand = keyed.map((k) => k[2]);
    } else {
    // candidates: unknown cells in lines with smallest placement counts
    const lines = [];
    for (let y = 0; y < h; y++) if (this.rowUnkCount(y) > 0) lines.push([this.lineCount(y, work), y]);
    for (let x = 0; x < w; x++) if (this.colUnkCount(x) > 0) lines.push([this.lineCount(h + x, work), h + x]);
    lines.sort((a, b) => a[0] - b[0]);
    const candSet = new Set(); cand = [];
    for (const [, id] of lines.slice(0, 30)) {
      const isRow = id < h, idx = isRow ? id : id - h, L = isRow ? w : h;
      for (let t = 0; t < L; t++) { const cell = isRow ? idx * w + t : t * w + idx; if (this.g[cell] === U && !candSet.has(cell)) { candSet.add(cell); cand.push(cell); } }
    }
    cand.sort((a, b) => Math.abs(this.belief(a)) - Math.abs(this.belief(b)));
    }
    let progress = false;
    for (const cell of cand) {
      if (probes >= maxProbes || work.cost > work.limit) break;
      if (this.g[cell] !== U) continue;
      if (allCells) {
        const x0 = cell % w, y0 = (cell / w) | 0;
        if (this.probedRV[cell] === this.rowVer[y0] && this.probedCV[cell] === this.colVer[x0]) continue;
        this.probedRV[cell] = this.rowVer[y0]; this.probedCV[cell] = this.colVer[x0];
      } else if (this.probedAt[cell] === this.trailLen) continue;
      probes++;
      this.probedAt[cell] = this.trailLen;
      if (this._failedOnly) {
        const badVal = this.belief(cell) >= 0 ? E : F;
        const tB = this.trial(cell, badVal, work, depth);
        if (tB.status === 'solved') { this.setCell(cell, badVal, -2, depth); const st2 = this.propagate(work, [(cell / w) | 0, h + (cell % w)], depth); return st2 === 'solved' ? 'solved' : st2 === 'contradiction' ? 'contradiction' : 'progress'; }
        if (tB.status === 'contradiction') {
          this.setCell(cell, badVal === F ? E : F, -2, depth);
          const st = this.propagate(work, [(cell / w) | 0, h + (cell % w)], depth);
          if (st === 'contradiction') return 'contradiction';
          if (st === 'solved') return 'solved';
          progress = true;
        } else {
          if (badVal === F) this.gainF[cell] = tB.settled.length; else this.gainE[cell] = tB.settled.length;
        }
        continue;
      }
      const tF = this.trial(cell, F, work, depth);
      if (tF.status === 'solved') { this.setCell(cell, F, -2, depth); const st2 = this.propagate(work, [(cell / w) | 0, h + (cell % w)], depth); return st2 === 'solved' ? 'solved' : st2 === 'contradiction' ? 'contradiction' : 'progress'; }
      const tE = this.trial(cell, E, work, depth);
      if (tE.status === 'solved') { this.setCell(cell, E, -2, depth); const st2 = this.propagate(work, [(cell / w) | 0, h + (cell % w)], depth); return st2 === 'solved' ? 'solved' : st2 === 'contradiction' ? 'contradiction' : 'progress'; }
      const cF = tF.status === 'contradiction', cE = tE.status === 'contradiction';
      if (cF && cE) { this.setCell(cell, F, -2, depth); const st3 = this.propagate(work, [(cell / w) | 0, h + (cell % w)], depth); return st3 === 'solved' ? 'solved' : 'contradiction'; }
      this.gainF[cell] = tF.settled.length;
      this.gainE[cell] = tE.settled.length;
      const x = cell % w, y = (cell / w) | 0;
      if (cF || cE) {
        this.setCell(cell, cF ? E : F, -2, depth);
        const st = this.propagate(work, [y, h + x], depth);
        if (st === 'contradiction') return 'contradiction';
        if (st === 'solved') return 'solved';
        progress = true;
        continue;
      }
      const mapE = new Map(tE.settled);
      const seeds = [];
      for (const [c2, v2] of tF.settled) if (mapE.get(c2) === v2 && this.g[c2] === U) { this.setCell(c2, v2, -2, depth); seeds.push((c2 / w) | 0, h + (c2 % w)); progress = true; }
      if (seeds.length) {
        const st = this.propagate(work, seeds, depth);
        if (st === 'contradiction') return 'contradiction';
        if (st === 'solved') return 'solved';
      }
    }
    if (!progress) break;
  }
  return this.unknowns === 0 ? 'solved' : 'stuck';
};
Solver2.prototype.bpRefresh = function (work, maxUpdates) {
  let updates = 0;
  while (this.bpDirtyList.length && updates < maxUpdates) {
    const lines = this.bpDirtyList.splice(0);
    let li = 0;
    for (; li < lines.length; li++) {
      const id = lines[li];
      this.bpDirtyFlag[id] = 0;
      if (updates >= maxUpdates || work.cost > work.limit) break;
      updates++;
      if (!this.lineMarginals(id, work)) { for (let j = li + 1; j < lines.length; j++) { this.bpDirtyFlag[lines[j]] = 0; } return false; }
    }
    // re-queue unprocessed remainder (keep flags set, push back at front)
    if (li < lines.length) {
      const rest = lines.slice(li);
      for (const id of rest) this.bpDirtyFlag[id] = 1;
      this.bpDirtyList = rest.concat(this.bpDirtyList);
      break;
    }
  }
  return true;
};
Solver2.prototype.bpReinforce = function (work, rounds, r = 0.22) {
  for (let i = 0; i < rounds; i++) {
    for (let c = 0; c < this.n; c++) {
      if (this.g[c] !== U) continue;
      const push = r * Math.tanh(this.belief(c) * 0.7);
      this.rowMsg[c] += push; this.colMsg[c] += push;
    }
    this.markAllDirty();
    if (!this.bpRefresh(work, 3 * (this.p.w + this.p.h))) return false;
    if (work.cost > work.limit) return false;
  }
  return true;
};
Solver2.prototype.search3 = function (work, rng, opts = {}) {
  const { w, h } = this.p;
  const nodeCap = opts.nodeCap ?? 8000;
  const probeThresh = opts.probeThresh ?? 1300;
  const noise = opts.noise ?? 0.05;
  const phase = opts.phase ?? null;
  if (!this.nogoods) { this.nogoods = []; this.ngWatch = new Map(); }
  const nogoods = this.nogoods, ngWatch = this.ngWatch;
  const litOf = (cell, val) => cell * 2 + (val === F ? 1 : 0);
  const addNogood = (lits) => {
    if (!lits.length || lits.length > 24 || nogoods.length > 40000) return;
    const id = nogoods.length;
    nogoods.push(Int32Array.from(lits));
    for (const lit of lits) { if (!ngWatch.has(lit)) ngWatch.set(lit, []); ngWatch.get(lit).push(id); }
  };
  const ngViolated = (cell, val) => {
    const list = ngWatch.get(litOf(cell, val));
    if (!list) return -1;
    for (const id of list) {
      const lits = nogoods[id];
      let all = true;
      for (const lit of lits) { const c = lit >> 1; if (c === cell) continue; if (this.g[c] !== ((lit & 1) ? F : E)) { all = false; break; } }
      if (all) return id;
    }
    return -1;
  };
  const stack = [];
  let nodes = 0, sinceBP = 0, lastProbeUnk = Infinity, lastProbeNode = -100;
  const baseMark = this.trailLen;
  const conflictDepths = () => {
    const set = new Set();
    const cur = stack.length;
    const seen = new Set();
    const queue = [];
    const addLineCells = (lineId, beforePos) => {
      const isRow = lineId < h, idx = isRow ? lineId : lineId - h, L = isRow ? w : h;
      for (let t = 0; t < L; t++) {
        const cell = isRow ? idx * w + t : t * w + idx;
        if (this.g[cell] !== U && !seen.has(cell) && this.trailPos[cell] < beforePos) { seen.add(cell); queue.push(cell); }
      }
    };
    if (this.conflictNogood >= 0) {
      for (const lit of nogoods[this.conflictNogood]) { const c = lit >> 1; if (!seen.has(c)) { seen.add(c); queue.push(c); } }
    } else if (this.conflictLine >= 0) addLineCells(this.conflictLine, Infinity);
    const decLits = [];
    let curDep = false;
    let hasPlace = false;
    while (queue.length) {
      const cell = queue.pop();
      const d = this.depthOf[cell];
      this.activity[cell] += 0.3;
      if (d > 0 && d < cur) { if (!set.has(d)) { set.add(d); const fr = stack[d - 1]; if (fr.kind === 'cell') decLits.push(litOf(fr.cell, fr.val)); else hasPlace = true; } if (this.reasonLine[cell] === -2) hasPlace = true; continue; }
      if (d === cur && this.reasonLine[cell] >= 0) addLineCells(this.reasonLine[cell], this.trailPos[cell]);
      else if (d === cur && this.reasonLine[cell] === -2) { curDep = true; hasPlace = true; }
    }
    if (curDep && cur > 0) { if (stack[cur - 1].kind === 'cell') decLits.push(litOf(stack[cur - 1].cell, stack[cur - 1].val)); else hasPlace = true; }
    if (decLits.length && !hasPlace) addNogood(decLits);
    return set;
  };
  const applyFrame = (fr) => {
    const depth = stack.length;
    if (fr.kind === 'cell') {
      this.setCell(fr.cell, fr.val, -1, depth);
      return this.propagate(work, [(fr.cell / w) | 0, h + (fr.cell % w)], depth);
    }
    const mask = fr.pls[fr.pi];
    const isRow = fr.id < h, idx = isRow ? fr.id : fr.id - h, L = isRow ? w : h;
    const seeds = [fr.id];
    for (let t = 0; t < L; t++) {
      const cell = isRow ? idx * w + t : t * w + idx;
      if (this.g[cell] === U) { this.setCell(cell, ((mask >> BigInt(t)) & 1n) ? F : E, -1, depth); seeds.push(isRow ? h + t : t); }
    }
    return this.propagate(work, seeds, depth);
  };
  const frameHasNext = (fr) => fr.kind === 'cell' ? fr.side === 0 : fr.pi + 1 < fr.pls.length;
  const frameAdvance = (fr) => {
    if (fr.kind === 'cell') { fr.side = 1; fr.val = fr.val === F ? E : F; this.activity[fr.cell] += 1; }
    else fr.pi++;
  };
  const resolveConflict = (csetIn) => {
    let cset = csetIn;
    while (stack.length) {
      const fr = stack[stack.length - 1];
      for (const d of cset) if (d < stack.length) fr.cset.add(d);
      if (frameHasNext(fr)) {
        frameAdvance(fr);
        nodes++;
        this.undoTo(fr.mark);
        if (fr.kind === 'cell') {
          const ng = ngViolated(fr.cell, fr.val);
          if (ng >= 0) { this.conflictNogood = ng; this.conflictLine = -1; cset = conflictDepths(); continue; }
        }
        const st = applyFrame(fr);
        if (st === 'solved') return 'solved';
        if (st === 'stuck') return 'ok';
        this.conflictNogood = -1;
        cset = conflictDepths();
        continue;
      }
      if (!fr.cset.size) { stack.pop(); this.undoTo(fr.mark); cset = new Set(); continue; }
      const target = Math.max(...fr.cset);
      const merged = new Set(fr.cset);
      while (stack.length > target) { const pf = stack.pop(); this.undoTo(pf.mark); for (const d of pf.cset) merged.add(d); }
      if (!stack.length) break;
      cset = merged;
    }
    return null;
  };
  const chooseBranch = () => {
    let bestId = -1, bestCnt = Infinity;
    for (let y = 0; y < h; y++) if (this.rowUnkCount(y) > 0) { const c = this.lineCount(y, work); if (c < bestCnt) { bestCnt = c; bestId = y; } }
    for (let x = 0; x < w; x++) if (this.colUnkCount(x) > 0) { const c = this.lineCount(h + x, work); if (c < bestCnt) { bestCnt = c; bestId = h + x; } }
    if (bestId >= 0 && bestCnt <= 128) {
      const pls = this.placements(bestId, 128, work);
      if (pls.length) return { kind: 'place', id: bestId, pls, pi: 0, mark: this.trailLen, cset: new Set() };
    }
    let bestCell = -1, bestScore = -Infinity, bestVal = F;
    const useGain = this.unknowns <= probeThresh && this.gainF;
    for (let cell = 0; cell < this.n; cell++) {
      if (this.g[cell] !== U) continue;
      const b = this.belief(cell);
      let score, val;
      if (useGain && this.probedAt[cell] >= 0 && (this.gainF[cell] + this.gainE[cell]) > 0) {
        const gF = this.gainF[cell], gE = this.gainE[cell];
        score = Math.min(gF, gE) * 10 + (gF + gE) + Math.min(10, this.activity[cell]) + rng() * 0.5;
        val = gF >= gE ? F : E;
      } else {
        score = Math.abs(b) + Math.min(3, this.activity[cell] * 0.1) + rng() * noise;
        val = phase && phase[cell] !== U && Math.abs(b) < 1.5 ? phase[cell] : (b >= 0 ? F : E);
      }
      if (score > bestScore) { bestScore = score; bestCell = cell; bestVal = val; }
    }
    if (bestCell < 0) return null;
    return { kind: 'cell', cell: bestCell, val: bestVal, side: 0, mark: this.trailLen, cset: new Set() };
  };
  while (true) {
    if (this.unknowns === 0) return this.g.slice();
    if (work.cost > work.limit || nodes > nodeCap) { this.undoTo(baseMark); this.lastNodes = nodes; return null; }
    if (this.unknowns < this.minUnk) { this.minUnk = this.unknowns; this.bestGrid = this.g.slice(); }
    if (this.unknowns <= probeThresh) {
      const pr = this.probeFixpoint(work, stack.length, 100000, true);
      if (pr === 'solved') return this.g.slice();
      if (pr === 'contradiction') {
        this.conflictLine = -1; this.conflictNogood = -1;
        const r = resolveConflict(new Set());
        if (r === 'solved') return this.g.slice();
        if (!r) { this.undoTo(baseMark); this.lastNodes = nodes; return null; }
        continue;
      }
    } else if (nodes - lastProbeNode >= 25) {
      lastProbeNode = nodes;
      const pr = this.probeFixpoint(work, stack.length, 60, true);
      if (pr === 'solved') return this.g.slice();
      if (pr === 'contradiction') {
        this.conflictLine = -1; this.conflictNogood = -1;
        const r = resolveConflict(new Set());
        if (r === 'solved') return this.g.slice();
        if (!r) { this.undoTo(baseMark); this.lastNodes = nodes; return null; }
        continue;
      }
    }
    if (sinceBP >= (opts.bpEvery ?? 60)) { sinceBP = 0; this.bpRefresh(work, 3 * (w + h)); }
    const fr = chooseBranch();
    if (!fr) return this.unknowns === 0 ? this.g.slice() : null;
    if (fr.kind === 'cell') {
      const ng = ngViolated(fr.cell, fr.val);
      if (ng >= 0) { fr.val = fr.val === F ? E : F; fr.side = 1; }
    }
    stack.push(fr);
    nodes++; sinceBP++;
    const st = applyFrame(fr);
    if (st === 'solved') return this.g.slice();
    if (st === 'stuck') continue;
    this.conflictNogood = -1;
    const r = resolveConflict(conflictDepths());
    if (r === 'solved') return this.g.slice();
    if (!r) { this.undoTo(baseMark); this.lastNodes = nodes; return null; }
  }
};

// search4: CDCL over cell decisions with line-reason 1UIP learning.


// lit: 2*cell = (cell=F) true; 2*cell+1 = (cell=E) true. neg(l)=l^1
const litVal = (g, l) => { const v = g[l >> 1]; return v === 0 ? 0 : ((v === F) === ((l & 1) === 0) ? 1 : -1); };

Solver2.prototype.search4 = function (work, rng, opts = {}) {
  const { w, h } = this.p;
  const nodeCap = opts.nodeCap ?? 100000;
  const conflictCap = opts.conflictCap ?? 200000;
  const baseMark = this.trailLen;
  const phase = opts.phase ?? null;
  // root probing (path-independent fixes)
  if (opts.rootProbe) {
    const pr = this.probeFixpoint(work, 0, 100000, true);
    if (pr === 'solved') return this.g.slice();
    if (pr === 'contradiction') { this.undoTo(baseMark); return null; }
  }
  const stack = []; // {cell, val, mark}
  const seen = new Uint8Array(this.n);
  const clauses = this.clauses ??= []; // arrays of lits; [0],[1] watched
  const watch = this.watch ??= Array.from({ length: 2 * this.n }, () => []);
  const reasonCl = this._reasonCl ??= new Int32Array(this.n).fill(-1);
  this._rootTrail = this.trailLen;
  const act = this.activity;
  let varInc = 1;
  let conflicts = 0, nodes = 0;
  let lubyIdx = 0, restartAt = 100;
  const luby = (i) => { // standard luby sequence
    let k = 1; while ((1 << k) - 1 < i + 1) k++;
    if (i + 1 === (1 << k) - 1) return 1 << (k - 1);
    return luby(i - ((1 << (k - 1)) - 1));
  };
  const bump = (cell) => { act[cell] += varInc; if (act[cell] > 1e100) { for (let i = 0; i < this.n; i++) act[i] *= 1e-100; varInc *= 1e-100; } };

  const explainCache = new Map();
  const explain = (cell) => {
    // minimal subset of reason-line assignments forcing cell (greedy removal)
    const rl = this.reasonLine[cell];
    const isRow = rl < h, idx = isRow ? rl : rl - h;
    const L = isRow ? w : h;
    const ls = isRow ? this.rowLS[rl] : this.colLS[idx];
    const val = this.g[cell];
    const tpos = isRow ? cell % w : (cell / w) | 0;
    const bit = 1n << BigInt(tpos);
    // assigned cells in line (excluding cell itself), as [pos, val]
    const tp = this.trailPos[cell];
    const assigned = [];
    let fmA = 0n, emA = 0n;
    for (let t = 0; t < L; t++) {
      const c = isRow ? idx * w + t : t * w + idx;
      if (c !== cell && this.g[c] !== 0 && this.trailPos[c] < tp) { assigned.push(t); if (this.g[c] === F) fmA |= 1n << BigInt(t); else emA |= 1n << BigInt(t); }
    }
    const key = (fmA << 72n) | emA | (BigInt(tpos) << 144n) | (BigInt(rl) << 152n);
    const hit = explainCache.get(key);
    if (hit) return hit;
    const forces = (set) => {
      work.cost += 15;
      let fm2 = 0n, em2 = 0n;
      for (const t of set) { const c = isRow ? idx * w + t : t * w + idx; if (this.g[c] === F) fm2 |= 1n << BigInt(t); else em2 |= 1n << BigInt(t); }
      const r = ls.solve(fm2, em2);
      if (!r) return false;
      return val === F ? (r.f & bit) !== 0n : (r.e & bit) !== 0n;
    };
    let S = assigned.slice();
    // window reason: assigned cells near cell, verified; widen until forces
    const maxRun = Math.max(...(isRow ? this.p.rows[idx] : this.p.cols[idx]), 1);
    let win = maxRun * 2 + 8;
    let ok = false;
    while (!ok) {
      const cand = assigned.filter((t) => Math.abs(t - tpos) <= win);
      if (forces(cand)) { S = cand; ok = true; }
      else if (win >= L) { S = assigned; ok = true; }
      else win *= 2;
    }
    const out = S.map((t) => { const c = isRow ? idx * w + t : t * w + idx; return 2 * c + (this.g[c] === F ? 0 : 1); });
    if (explainCache.size > 50000) explainCache.clear();
    explainCache.set(key, out);
    return out;
  };

  const reasonLits = (cell, out) => {
    const rc = reasonCl[cell];
    if (rc >= 0) { for (const l of clauses[rc]) if ((l >> 1) !== cell) out.push(l ^ 1); return; }
    const rl = this.reasonLine[cell];
    if (rl < 0) return; // decision or probe fix: no expansion
    for (const l of explain(cell)) out.push(l);
  };

  // propagate learned clauses (watched); returns conflict clause idx or -1
  const propClauses = (depth) => {
    let ci = 0;
    // process newly assigned cells since last call: use trail scan from propMark
    while (this._propMark < this.trailLen) {
      work.cost += 2;
      const cell = this.trail[this._propMark++];
      const falseLit = 2 * cell + (this.g[cell] === F ? 1 : 0); // lit that became false
      const wl = watch[falseLit];
      let wi = 0;
      while (wi < wl.length) {
        const cidx = wl[wi];
        const cl = clauses[cidx];
        if (cl[0] === falseLit) { cl[0] = cl[1]; cl[1] = falseLit; }
        // cl[1] is the false watched lit; try to find replacement
        if (litVal(this.g, cl[0]) === 1) { wi++; continue; }
        let found = false;
        for (let k = 2; k < cl.length; k++) {
          if (litVal(this.g, cl[k]) !== -1) { const t = cl[1]; cl[1] = cl[k]; cl[k] = t; watch[cl[1]].push(cidx); found = true; break; }
        }
        if (found) { wl[wi] = wl[wl.length - 1]; wl.pop(); continue; }
        const v0 = litVal(this.g, cl[0]);
        if (v0 === -1) return cidx; // conflict
        // unit: assert cl[0]
        const ac = cl[0] >> 1;
        this.setCell(ac, (cl[0] & 1) === 0 ? F : E, -3, depth);
        reasonCl[ac] = cidx;
        wi++;
      }
    }
    return -1;
  };
  this._propMark = this.trailLen;

  const analyze = (conflictClauseIdx) => {
    const learnt = [0]; // placeholder for UIP at [0]
    let counter = 0;
    let p = -1;
    let idx = this.trailLen - 1;
    const curDepth = stack.length;
    const lits = [];
    if (conflictClauseIdx >= 0) { for (const l of clauses[conflictClauseIdx]) lits.push(l ^ 1); }
    else {
      const rl = this.conflictLine;
      const isRow = rl < h, idxl = isRow ? rl : rl - h;
      const L = isRow ? w : h;
      for (let t = 0; t < L; t++) { const c = isRow ? idxl * w + t : t * w + idxl; if (this.g[c] !== 0) lits.push(2 * c + (this.g[c] === F ? 0 : 1)); }
    }
    do {
      work.cost += 3;
      for (const l of lits) {
        const c = l >> 1;
        if (!seen[c] && this.depthOf[c] > 0) {
          bump(c);
          seen[c] = 1;
          if (this.depthOf[c] >= curDepth) counter++;
          else learnt.push(l ^ 1);
        }
      }
      while (!seen[this.trail[idx]]) idx--;
      p = this.trail[idx--];
      seen[p] = 0;
      counter--;
      lits.length = 0;
      if (counter > 0) reasonLits(p, lits);
    } while (counter > 0);
    learnt[0] = 2 * p + (this.g[p] === F ? 1 : 0); // UIP: negation of p's assignment
    // clause minimization (self-subsuming, MiniSat-style)
    if (false && learnt.length > 1) {
      const reasonLitsHas = (c) => this.reasonLine[c] >= 0 || reasonCl[c] >= 0;
      const stack2 = [];
      const seen2 = [];
      const litRedundant = (l0) => {
        stack2.length = 0; stack2.push(l0);
        const mark = seen2.length;
        while (stack2.length) {
          const l = stack2.pop();
          const c = l >> 1;
          if (!reasonLitsHas(c)) { for (let i = mark; i < seen2.length; i++) seen[seen2[i]] = 0; seen2.length = mark; return false; }
          const rl2 = [];
          reasonLits(c, rl2);
          for (const a of rl2) {
            const ac = a >> 1;
            if (!seen[ac] && this.depthOf[ac] > 0) {
              if (!reasonLitsHas(ac)) { for (let i = mark; i < seen2.length; i++) seen[seen2[i]] = 0; seen2.length = mark; return false; }
              seen[ac] = 1; seen2.push(ac); stack2.push(a);
            }
          }
        }
        return true;
      };
      let j = 1;
      for (let i = 1; i < learnt.length; i++) {
        if (!reasonLitsHas(learnt[i] >> 1) || !litRedundant(learnt[i])) learnt[j++] = learnt[i];
        else seen[learnt[i] >> 1] = 0;
      }
      learnt.length = j;
      for (const c of seen2) seen[c] = 0;
    }
    for (let i = 1; i < learnt.length; i++) seen[learnt[i] >> 1] = 0;
    // backjump level = max depth among learnt[1..]
    let bt = 0;
    for (let i = 1; i < learnt.length; i++) { const d = this.depthOf[learnt[i] >> 1]; if (d > bt) { bt = d; const t = learnt[1]; learnt[1] = learnt[i]; learnt[i] = t; } }
    // LBD
    const levels = new Set();
    for (const l of learnt) levels.add(this.depthOf[l >> 1]);
    const lbd = levels.size;
    return { learnt, bt, lbd };
  };

  const addClause = (cl, lbd = 99) => {
    const idx = clauses.length;
    clauses.push(cl);
    (this._lbd ??= []).push(lbd);
    if (cl.length > 1) { watch[cl[0]].push(idx); watch[cl[1]].push(idx); }
    return idx;
  };
  const reduceDB = () => {
    // remove half of high-LBD clauses (not reasons for current assignments)
    const cand = [];
    for (let i = 0; i < clauses.length; i++) {
      if (!clauses[i] || clauses[i].length <= 2) continue;
      if ((this._lbd[i] ?? 99) <= 5) continue;
      let isReason = false;
      for (const l of clauses[i]) { if (reasonCl[l >> 1] === i && this.g[l >> 1] !== 0) { isReason = true; break; } }
      if (!isReason) cand.push(i);
    }
    cand.sort((a, b) => (this._lbd[b] - this._lbd[a]) || (clauses[b].length - clauses[a].length));
    const remove = new Set(cand.slice(0, cand.length >> 1));
    if (!remove.size) return;
    for (let l = 0; l < watch.length; l++) watch[l] = watch[l].filter((ci) => !remove.has(ci));
    for (const i of remove) clauses[i] = null;
  };

  const undoStackTo = (depth) => {
    while (stack.length > depth) {
      const fr = stack.pop();
      // save phase
      if (phase) phase[fr.cell] = fr.val;
      this.undoTo(depth === 0 && stack.length === 0 ? this._rootTrail : fr.mark);
    }
    this._propMark = this.trailLen;
  };

  // full propagation: lines + clauses interleaved. Returns {st, confIdx}
  const fullPropagate = (depth) => {
    let st = 'stuck';
    if (stack.length === 0 && this._needProp !== false) { st = this.propagate(work, this.allSeeds(), 0); this._needProp = false; }
    else if (this._pendingSeeds) { st = this.propagate(work, this._pendingSeeds, depth); this._pendingSeeds = null; }
    if (st === 'solved') return { st, confIdx: -2 };
    if (st === 'contradiction') return { st, confIdx: -1 };
    for (;;) {
      const ci = propClauses(depth);
      if (ci >= 0) return { st: 'stuck', confIdx: ci };
      const seeds = [];
      for (let i = this._lastTrail ?? baseMark; i < this.trailLen; i++) { const c = this.trail[i]; seeds.push((c / w) | 0, h + (c % w)); }
      this._lastTrail = this.trailLen;
      if (!seeds.length) return { st: 'stuck', confIdx: -2 };
      st = this.propagate(work, seeds, depth);
      if (st !== 'stuck') return { st, confIdx: st === 'contradiction' ? -1 : -2 };
    }
  };

  // handle conflict: analyze, learn, backjump, assert. Returns 'solved'|'unsat'|null
  const handleConflict = (confIdx, st) => {
    conflicts++;
    if (stack.length === 0) return 'unsat';
    const { learnt, bt, lbd } = analyze(st === 'contradiction' ? -1 : confIdx);
    varInc *= 1 / 0.95;
    const cidx = addClause(learnt, lbd);
    undoStackTo(bt);
    const uip = learnt[0];
    this.setCell(uip >> 1, (uip & 1) === 0 ? F : E, -3, bt);
    reasonCl[uip >> 1] = cidx;
    if (bt === 0) this._rootTrail = this.trailLen;
    this._pendingSeeds = [((uip >> 1) / w) | 0, h + ((uip >> 1) % w)];
    this._propMark = this.trailLen - 1;
    this._lastTrail = this.trailLen - 1;
    if (conflicts >= restartAt) {
      lubyIdx++; restartAt = conflicts + luby(lubyIdx) * 150;
      undoStackTo(0); this._needProp = true;
      this.bpRefresh(work, 2 * (w + h));
      if (conflicts % 3000 < 150) reduceDB();
      if (conflicts - (this._lastRootProbe ?? 0) > 4000) {
        this._lastRootProbe = conflicts;
        const pr = this.probeFixpoint(work, 0, 100000, true);
        if (pr === 'solved') return 'solved';
        if (pr === 'contradiction') return 'unsat';
        this._rootTrail = this.trailLen;
        this._propMark = this.trailLen;
        this._lastTrail = this.trailLen;
      }
    }
    return null;
  };

  // CDCL probing trial: returns 'conflict' (learnt applied) | 'ok' | 'solved' | 'unsat'
  const probeTrial = (cell, val) => {
    const depth = stack.length;
    stack.push({ cell, val, mark: this.trailLen });
    this.setCell(cell, val, -1, stack.length);
    this._pendingSeeds = [(cell / w) | 0, h + (cell % w)];
    this._propMark = this.trailLen - 1;
    this._lastTrail = this.trailLen - 1;
    const { st, confIdx } = fullPropagate(stack.length);
    if (st === 'solved') return 'solved';
    if (st === 'contradiction' || confIdx >= 0) {
      const r = handleConflict(confIdx, st);
      return r ?? 'conflict';
    }
    const gain = this.trailLen - stack[stack.length - 1].mark;
    undoStackTo(depth);
    this._lastTrail = this.trailLen;
    return gain;
  };

  while (true) {
    if (work.cost > work.limit || nodes > nodeCap || conflicts > conflictCap) { this.lastNodes = nodes; this.lastConflicts = conflicts; undoStackTo(0); return null; }
    const depth = stack.length;
    const { st, confIdx } = fullPropagate(depth);
    if (st === 'solved') { this.lastNodes = nodes; this.lastConflicts = conflicts; return this.g.slice(); }
    if (st === 'stuck' && confIdx === -2 && this.unknowns < this.minUnk) { this.minUnk = this.unknowns; this.bestGrid = this.g.slice(); }
    if (st === 'contradiction' || confIdx >= 0) {
      const r = handleConflict(confIdx, st);
      if (r === 'solved') { this.lastNodes = nodes; this.lastConflicts = conflicts; return this.g.slice(); }
      if (r === 'unsat') { this.lastNodes = nodes; this.lastConflicts = conflicts; undoStackTo(0); return null; }
      continue;
    }
    // CDCL probing in core
    if (this.unknowns <= (opts.probeThresh ?? 900)) {
      if (!this.probedRV) { this.probedRV = new Int32Array(this.n).fill(-1); this.probedCV = new Int32Array(this.n).fill(-1); }
      const cand = [];
      for (let c = 0; c < this.n; c++) {
        if (this.g[c] !== 0) continue;
        const x = c % w, y = (c / w) | 0;
        if (this.probedRV[c] === this.rowVer[y] && this.probedCV[c] === this.colVer[x]) continue;
        cand.push(c);
      }
      const keyed = cand.map((c) => [Math.min(this.lineCount((c / w) | 0, work), this.lineCount(h + (c % w), work)), c]);
      keyed.sort((a, b) => a[0] - b[0]);
      const candS = keyed.map((k) => k[1]);
      let probed = 0, acted = false;
      for (const cell of candS) {
        if (probed >= 100 || work.cost > work.limit) break;
        if (this.g[cell] !== 0) continue;
        const x = cell % w, y = (cell / w) | 0;
        if (this.probedRV[cell] === this.rowVer[y] && this.probedCV[cell] === this.colVer[x]) continue;
        this.probedRV[cell] = this.rowVer[y]; this.probedCV[cell] = this.colVer[x];
        probed++;
        const pref = this.belief(cell) >= 0 ? F : E;
        let r = probeTrial(cell, pref === F ? E : F); // try unlikely value first (failed-literal hunt)
        if (r === 'solved') { this.lastNodes = nodes; this.lastConflicts = conflicts; return this.g.slice(); }
        if (r === 'unsat') { this.lastNodes = nodes; this.lastConflicts = conflicts; undoStackTo(0); return null; }
        if (r === 'conflict') { acted = true; break; }
        if (this.g[cell] !== 0) { acted = true; break; }
        r = probeTrial(cell, pref);
        if (r === 'solved') { this.lastNodes = nodes; this.lastConflicts = conflicts; return this.g.slice(); }
        if (r === 'unsat') { this.lastNodes = nodes; this.lastConflicts = conflicts; undoStackTo(0); return null; }
        if (r === 'conflict') { acted = true; break; }
        if (this.g[cell] !== 0) { acted = true; break; }
      }
      if (acted) continue;
    }
    // decide
    nodes++;
    // placement branching: line with fewest placements
    if (opts.placeBranch) {
      let bestId = -1, bestCnt = Infinity;
      for (let id = 0; id < w + h; id++) {
        const cnt = this.lineCount(id, work);
        if (cnt > 1 && cnt < bestCnt) { bestCnt = cnt; bestId = id; }
      }
      if (bestId >= 0 && bestCnt <= 48) {
        const pls = this.placements(bestId, 48, work);
        if (pls.length > 1) {
          // choose placement by phase/belief agreement (pls are BigInt masks, bit=F)
          let bestPl = pls[0], bestScore = -Infinity;
          const isRow = bestId < h, idx = isRow ? bestId : bestId - h;
          const L = isRow ? w : h;
          for (const pl of pls) {
            let sc = 0;
            for (let t = 0; t < L; t++) {
              const cell = isRow ? idx * w + t : t * w + idx;
              if (this.g[cell] !== 0) continue;
              const v = ((pl >> BigInt(t)) & 1n) ? F : E;
              if (phase && phase[cell]) sc += phase[cell] === v ? 2 : -2;
              sc += (v === F ? 1 : -1) * this.belief(cell) * 0.1;
            }
            if (sc > bestScore) { bestScore = sc; bestPl = pl; }
          }
          stack.push({ cell: -1, val: 0, mark: this.trailLen, place: bestPl, lineId: bestId });
          const d = stack.length;
          for (let t = 0; t < L; t++) {
            const cell = isRow ? idx * w + t : t * w + idx;
            if (this.g[cell] === 0) this.setCell(cell, ((bestPl >> BigInt(t)) & 1n) ? F : E, -4, d);
          }
          this._pendingSeeds = this.allSeeds();
          this._propMark = this.trailLen - 1;
          this._lastTrail = this.trailLen - 1;
          continue;
        }
      }
    }
    let best = -1, bestAct = -1;
    if (opts.decMode === 'core' && this.unknowns <= 1200) {
      if (!this._coreSet || nodes - (this._coreAt ?? -999) >= 200) {
        this._coreAt = nodes;
        const comp = new Int32Array(this.n).fill(-1);
        let bestComp = null;
        for (let c = 0; c < this.n; c++) {
          if (this.g[c] !== 0 || comp[c] >= 0) continue;
          const cells = [];
          const stack2 = [c]; comp[c] = 1;
          while (stack2.length) {
            const u = stack2.pop(); cells.push(u);
            const x = u % w, y = (u / w) | 0;
            for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
              const nx = x + dx, ny = y + dy;
              if (nx < 0 || ny < 0 || nx >= w || ny >= h) continue;
              const v = ny * w + nx;
              if (this.g[v] === 0 && comp[v] < 0) { comp[v] = 1; stack2.push(v); }
            }
          }
          if (!bestComp || cells.length > bestComp.length) bestComp = cells;
        }
        this._coreSet = new Set(bestComp ?? []);
      }
      for (const c of this._coreSet) {
        if (this.g[c] === 0) {
          const a = act[c] + Math.abs(this.belief(c)) * 10;
          if (a > bestAct) { bestAct = a; best = c; }
        }
      }
    }
    if (best < 0 && opts.decMode === 'bp') {
      for (let c = 0; c < this.n; c++) {
        if (this.g[c] === 0) {
          const a = Math.abs(this.belief(c)) * 1000 + act[c] * 0.001 + (opts.noise ? rng() * opts.noise * 10 : 0);
          if (a > bestAct) { bestAct = a; best = c; }
        }
      }
    } else {
      for (let c = 0; c < this.n; c++) {
        if (this.g[c] === 0) {
          const a = act[c] + Math.abs(this.belief(c)) * 0.01;
          if (a > bestAct) { bestAct = a; best = c; }
        }
      }
    }
    if (best < 0) { this.lastNodes = nodes; this.lastConflicts = conflicts; return this.g.slice(); }
    let val;
    if (phase && phase[best]) val = phase[best];
    else val = this.belief(best) >= 0 ? F : E;
    if (opts.noise && rng() < opts.noise) val = val === F ? E : F;
    stack.push({ cell: best, val, mark: this.trailLen });
    this.setCell(best, val, -1, stack.length);
    this._pendingSeeds = [(best / w) | 0, h + (best % w)];
    this._propMark = this.trailLen - 1;
    this._lastTrail = this.trailLen - 1;
  }
};







const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';


function solvePuzzle(p, budget, seedShift = 0) {
  const work = { cost: 0, limit: budget };
  const S = new Solver2(p);
  const rng = rngFrom((hashPuzzle(p) + seedShift * 2654435761) >>> 0);
  const st0 = S.propagate(work, S.allSeeds());
  if (st0 === 'solved') return { g: S.g.slice(), cost: work.cost };
  const rootMark = S.trailLen;
  let phase = null;
  // BP init once
  S.markAllDirty();
  S.bpRefresh(work, 12 * (S.p.w + S.p.h));
  S.bpReinforce(work, 12);
  const baseRowMsg = S.rowMsg.slice(), baseColMsg = S.colMsg.slice();
  const slices = [
    { e: 's4', frac: 0.34, decMode: 'bp', reinf: 14, bpNoise: 0 },
    { e: 's3', frac: 0.34, probeThresh: 1600, noise: 0.02, reinf: 14, bpNoise: 0 },
    { e: 's4', frac: 0.32, decMode: 'vsids', reinf: 10, bpNoise: 2 },
    { e: 's3', frac: 0.36, probeThresh: 1300, noise: 0.1, reinf: 10, bpNoise: 1.5 },
    { e: 's3', frac: 0.36, probeThresh: 1500, noise: 0.15, reinf: 12, bpNoise: 2.5 },
    { e: 's4', frac: 0.38, decMode: 'bp', reinf: 18, bpNoise: 3 },
    { e: 's3', frac: 0.40, probeThresh: 2000, noise: 0.2, reinf: 16, bpNoise: 3 },
  ];
  const rot = seedShift % slices.length;
  const ordered = slices.slice(rot).concat(slices.slice(0, rot));
  for (const sl of ordered) {
    if (work.cost >= work.limit) break;
    const sliceBudget = Math.floor(budget * sl.frac);
    S.rowMsg.set(baseRowMsg); S.colMsg.set(baseColMsg);
    if (sl.bpNoise) for (let c = 0; c < S.n; c++) { S.rowMsg[c] += (rng() - 0.5) * sl.bpNoise; S.colMsg[c] += (rng() - 0.5) * sl.bpNoise; }
    S.markAllDirty();
    S.bpRefresh(work, 3 * (S.p.w + S.p.h));
    if (sl.reinf) S.bpReinforce(work, Math.min(sl.reinf, 8));
    S.minUnk = S.unknowns;
    const sub = { cost: work.cost, limit: Math.min(work.limit, work.cost + sliceBudget) };
    let g = null;
    if (sl.e === 's4') g = S.search4(sub, rng, { phase: phase ? phase.slice() : null, rootProbe: true, decMode: sl.decMode });
    else g = S.search3(sub, rng, { nodeCap: 80000, noise: sl.noise, phase, probeThresh: sl.probeThresh });
    work.cost = sub.cost;
    if (g && verifyGrid(p, g)) return { g, cost: work.cost };
    if (S.bestGrid) phase = S.bestGrid;
    S.undoTo(rootMark);
  }
  // fallback: bestGrid completed by belief
  const g = new Int8Array(S.n);
  for (let c = 0; c < S.n; c++) g[c] = phase && phase[c] ? phase[c] : (S.belief(c) >= 0 ? F : E);
  return { g, cost: work.cost };
}

function main() {
  const ids = readdirSync(IN).filter((d) => existsSync(join(IN, d, 'puzzle.txt'))).sort();
  const puzzles = ids.map((id) => ({ id, p: parse(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8')) }));
  puzzles.sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
  const TOTAL = Number(process.env.NONO_BUDGET ?? 11000000);
  let remaining = TOTAL;
  const results = new Map();
  const unsolved = [];
  for (let i = 0; i < puzzles.length; i++) {
    const { id, p } = puzzles[i];
    const area = p.w * p.h;
    const left = puzzles.length - i;
    let budget;
    if (area <= 700) budget = Math.min(remaining, 150000);
    else if (area <= 1600) budget = Math.min(remaining, 600000);
    else budget = Math.floor(remaining / left);
    const t0 = Date.now();
    const { g, cost } = solvePuzzle(p, budget);
    const ok = verifyGrid(p, g);
    results.set(id, g);
    if (!ok) unsolved.push({ id, p });
    remaining -= cost;
    console.error(id, p.w + 'x' + p.h, ok ? 'OK' : 'FAIL', 'ms', Date.now() - t0, 'cost', cost, 'rem', remaining);
  }
  // retry rounds for unsolved
  for (let round = 1; round <= 3 && unsolved.length && remaining > 200000; round++) {
    const still = [];
    for (const { id, p } of unsolved) {
      const budget = Math.floor(remaining / unsolved.length);
      const t0 = Date.now();
      const { g, cost } = solvePuzzle(p, budget, round);
      const ok = verifyGrid(p, g);
      if (ok) results.set(id, g);
      else still.push({ id, p });
      remaining -= cost;
      console.error('retry' + round, id, ok ? 'OK' : 'FAIL', 'ms', Date.now() - t0, 'cost', cost, 'rem', remaining);
    }
    unsolved.length = 0;
    unsolved.push(...still);
  }
  for (const { id, p } of puzzles) {
    const g = results.get(id);
    let out = '';
    for (let y = 0; y < p.h; y++) {
      for (let x = 0; x < p.w; x++) out += g[y * p.w + x] === F ? '#' : '.';
      out += '\n';
    }
    mkdirSync(join(OUT, id), { recursive: true });
    writeFileSync(join(OUT, id, 'solution.txt'), out);
  }
}
main();
