// Nonogram solver core (dev version). Exact line DP + trail propagation + probing + DFS,
// plus alternating row/column placement local search for large puzzles.
// Work is budgeted in DP-cell units, never the clock. RNG seeded from puzzle content.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;

function parse(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const clue = (s) => { const a = s.trim().split(/\s+/).map(Number); return a.length === 1 && a[0] === 0 ? [] : a; };
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]));
  return { w, h, rows, cols };
}

function hashPuzzle(p) {
  let s = 2166136261 >>> 0;
  const mix = (n) => { s ^= n & 0xff; s = Math.imul(s, 16777619); s ^= (n >> 8) & 0xff; s = Math.imul(s, 16777619); };
  mix(p.w); mix(p.h);
  for (const c of p.rows) for (const v of c) mix(v + 3);
  for (const c of p.cols) for (const v of c) mix(v + 7);
  return s >>> 0;
}

function rngFrom(seed) {
  let a = seed >>> 0;
  return () => {
    a |= 0; a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ---------- exact line DP with reusable scratch ----------
// analyze(line, clue): line = Int8Array view (length L). Fills this.out (forced), this.prob
// (marginal P(filled)). Returns total placement count (float), or -1 on contradiction.
class LineDP {
  constructor(maxL, maxK) {
    const W = maxL + 1;
    this.pre = new Uint8Array((maxK + 1) * W);
    this.suf = new Uint8Array((maxK + 1) * W);
    this.cntF = new Float64Array((maxK + 1) * W);
    this.cntB = new Float64Array((maxK + 1) * W);
    this.ePre = new Int32Array(W);
    this.fPre = new Int32Array(W);
    this.canE = new Uint8Array(maxL);
    this.canF = new Uint8Array(maxL);
    this.fillCnt = new Float64Array(W);
    this.out = new Int8Array(maxL);
    this.prob = new Float64Array(maxL);
    this.W = W;
  }
  analyze(line, clue, work) {
    const L = line.length, k = clue.length, W = this.W;
    work.cost += (L + 1) * (k + 1) * 4;
    const { pre, suf, cntF, cntB, ePre, fPre, canE, fillCnt, out, prob } = this;
    ePre[0] = 0; fPre[0] = 0;
    for (let i = 0; i < L; i++) {
      ePre[i + 1] = ePre[i] + (line[i] === E ? 1 : 0);
      fPre[i + 1] = fPre[i] + (line[i] === F ? 1 : 0);
    }
    for (let i = 0; i <= L; i++) { pre[i] = fPre[i] === 0 ? 1 : 0; cntF[i] = pre[i]; }
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], jW = j * W, pW = (j - 1) * W;
      for (let i = 1; i <= L; i++) {
        let ok = pre[jW + i - 1] === 1 && line[i - 1] !== F;
        let ways = ok ? cntF[jW + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && ePre[i] - ePre[s] === 0) {
          const leftOk = j === 1 ? pre[s] === 1 : s >= 1 && line[s - 1] !== F && pre[pW + s - 1] === 1;
          if (leftOk) { ok = true; ways += j === 1 ? cntF[s] : cntF[pW + s - 1]; }
        }
        pre[jW + i] = ok ? 1 : 0;
        cntF[jW + i] = ways;
      }
    }
    const total = cntF[k * W + L];
    if (pre[k * W + L] !== 1 || total <= 0) return -1;
    for (let i = 0; i <= L; i++) { suf[k * W + i] = fPre[L] - fPre[i] === 0 ? 1 : 0; cntB[k * W + i] = suf[k * W + i]; }
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j], jW = j * W, nW = (j + 1) * W;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== F && suf[jW + i + 1] === 1;
        let ways = ok ? cntB[jW + i + 1] : 0;
        const e = i + len;
        if (e <= L && ePre[e] - ePre[i] === 0) {
          const rightOk = j === k - 1 ? suf[k * W + e] === 1 : e < L && line[e] !== F && suf[nW + e + 1] === 1;
          if (rightOk) { ok = true; ways += j === k - 1 ? cntB[k * W + e] : cntB[nW + e + 1]; }
        }
        suf[jW + i] = ok ? 1 : 0;
        cntB[jW + i] = ways;
      }
    }
    for (let c = 0; c < L; c++) {
      canE[c] = 0;
      if (line[c] === F) { prob[c] = 1; continue; }
      for (let j = 0; j <= k; j++) if (pre[j * W + c] === 1 && suf[j * W + c + 1] === 1) { canE[c] = 1; break; }
    }
    for (let i = 0; i <= L; i++) fillCnt[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j], jW = j * W, nW = (j + 1) * W;
      for (let s = 0; s + len <= L; s++) {
        if (ePre[s + len] - ePre[s] !== 0) continue;
        const leftOk = j === 0 ? pre[s] === 1 : s >= 1 && line[s - 1] !== F && pre[jW + s - 1] === 1;
        if (!leftOk) continue;
        const e = s + len;
        const rightOk = j === k - 1 ? suf[k * W + e] === 1 : e < L && line[e] !== F && suf[nW + e + 1] === 1;
        if (!rightOk) continue;
        const lw = j === 0 ? cntF[s] : cntF[jW + s - 1];
        const rw = j === k - 1 ? cntB[k * W + e] : cntB[nW + e + 1];
        const wgt = lw * rw;
        fillCnt[s] += wgt; fillCnt[e] -= wgt;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillCnt[c];
      if (line[c] !== F) prob[c] = run / total;
      const f = run > 0, e = canE[c] === 1;
      if (line[c] === F) { out[c] = F; continue; }
      if (!f && !e) return -1;
      out[c] = f && e ? U : f ? F : E;
    }
    return total;
  }

  // Boolean-only analysis: forced cells + contradiction, no counts/probs. Returns 0 ok, -1 contradiction.
  analyzeFast(line, clue, work) {
    const L = line.length, k = clue.length, W = this.W;
    work.cost += (L + 1) * (k + 1) * 2;
    const { pre, suf, ePre, fPre, canE, canF, out } = this;
    ePre[0] = 0; fPre[0] = 0;
    for (let i = 0; i < L; i++) { ePre[i + 1] = ePre[i] + (line[i] === E ? 1 : 0); fPre[i + 1] = fPre[i] + (line[i] === F ? 1 : 0); }
    for (let i = 0; i <= L; i++) pre[i] = fPre[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], jW = j * W, pW = (j - 1) * W;
      pre[jW] = 0;
      for (let i = 1; i <= L; i++) {
        let ok = line[i - 1] !== F && pre[jW + i - 1] === 1;
        const s = i - len;
        if (!ok && s >= 0 && ePre[i] - ePre[s] === 0) {
          const leftOk = j === 1 ? pre[s] === 1 : (s >= 1 && line[s - 1] !== F && pre[pW + s - 1] === 1);
          if (leftOk) ok = true;
        }
        pre[jW + i] = ok ? 1 : 0;
      }
    }
    if (pre[k * W + L] === 0) return -1;
    for (let i = 0; i <= L; i++) suf[k * W + i] = fPre[L] - fPre[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j], jW = j * W, nW = (j + 1) * W;
      suf[jW + L] = 0;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== F && suf[jW + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && ePre[e] - ePre[i] === 0) {
          const rightOk = j === k - 1 ? suf[k * W + e] === 1 : (e < L && line[e] !== F && suf[nW + e + 1] === 1);
          if (rightOk) ok = true;
        }
        suf[jW + i] = ok ? 1 : 0;
      }
    }
    for (let i = 0; i < L; i++) { canE[i] = 0; canF[i] = 0; }
    for (let i = 0; i < L; i++) {
      if (line[i] !== U) { out[i] = line[i]; continue; }
      for (let j = 0; j <= k; j++) {
        if (pre[j * W + i] === 1 && suf[j * W + i + 1] === 1) { canE[i] = 1; break; }
      }
    }
    const diff = this.diff ?? (this.diff = new Int32Array(W));
    diff.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        const e = s + len;
        if (ePre[e] - ePre[s] !== 0) continue;
        const leftOk = j === 0 ? pre[s] === 1 : (s >= 1 && line[s - 1] !== F && pre[j * W + s - 1] === 1);
        if (!leftOk) continue;
        const rightOk = j === k - 1 ? suf[k * W + e] === 1 : (e < L && line[e] !== F && suf[(j + 1) * W + e + 1] === 1);
        if (!rightOk) continue;
        diff[s]++; diff[e]--;
      }
    }
    { let acc = 0; for (let t = 0; t < L; t++) { acc += diff[t]; canF[t] = acc > 0 ? 1 : 0; } }
    for (let i = 0; i < L; i++) {
      if (line[i] !== U) continue;
      out[i] = canF[i] && !canE[i] ? F : canE[i] && !canF[i] ? E : U;
    }
    return 0;
  }
}

// Line distance DP for local search: min flips to satisfy clue from a full 0/1 assignment,
// plus per-cell forced costs (cost if cell=0, cost if cell=1) via fwd/bwd min-cost DP.
class Solver {
  constructor(p) {
    this.p = p;
    const { w, h } = p;
    this.g = new Int8Array(w * h);
    this.trail = new Int32Array(w * h);
    this.trailLen = 0;
    this.unknowns = w * h;
    const maxK = Math.max(1, ...p.rows.map((c) => c.length), ...p.cols.map((c) => c.length));
    this.dp = new LineDP(Math.max(w, h), maxK);
    this.lb = new Int8Array(Math.max(w, h));
    // per-line stats, refreshed lazily when dirty
    this.rowTotal = new Float64Array(h).fill(Infinity);
    this.colTotal = new Float64Array(w).fill(Infinity);
    this.rowProb = Array.from({ length: h }, () => new Float64Array(w));
    this.colProb = Array.from({ length: w }, () => new Float64Array(h));
    this.statDirtyR = new Uint8Array(h).fill(1);
    this.statDirtyC = new Uint8Array(w).fill(1);
    this.rowUnk = new Int32Array(h).fill(w);
    this.colUnk = new Int32Array(w).fill(h);
    this.activity = new Float64Array(w * h);
    this.minUnk = Infinity;
    this.onNode = null;
    this.q = new Int32Array(w + h);
    this.inq = new Uint8Array(w + h);
  }
  setCell(cell, val) {
    const { w } = this.p;
    this.g[cell] = val;
    this.trail[this.trailLen++] = cell;
    this.unknowns--;
    this.rowUnk[(cell / w) | 0]--;
    this.colUnk[cell % w]--;
    this.statDirtyR[(cell / w) | 0] = 1;
    this.statDirtyC[cell % w] = 1;
    if (this.depthOf) this.depthOf[cell] = this.curDepth ?? 0;
    if (this.trailPos) this.trailPos[cell] = this.trailLen - 1;
  }
  undoTo(mark) {
    const { w } = this.p;
    while (this.trailLen > mark) {
      const cell = this.trail[--this.trailLen];
      this.g[cell] = U;
      this.unknowns++;
      this.rowUnk[(cell / w) | 0]++;
      this.colUnk[cell % w]++;
      this.statDirtyR[(cell / w) | 0] = 1;
      this.statDirtyC[cell % w] = 1;
    }
  }
  gatherRow(y) { const { w } = this.p; for (let x = 0; x < w; x++) this.lb[x] = this.g[y * w + x]; return this.lb.subarray(0, w); }
  gatherCol(x) { const { w, h } = this.p; for (let y = 0; y < h; y++) this.lb[y] = this.g[y * w + x]; return this.lb.subarray(0, h); }
  // Propagate from queued lines. Queue entries: 0..h-1 rows, h..h+w-1 cols.
  // Returns 'solved' | 'stuck' | 'contradiction'. Cells set go on the trail.
  propagate(work, seeds) {
    const { w, h, rows, cols } = this.p;
    const q = this.q, inq = this.inq, cap = q.length;
    let qh = 0, qt = 0, qn = 0;
    const push = (li) => { if (!inq[li]) { inq[li] = 1; q[qt] = li; qt = (qt + 1) % cap; qn++; } };
    const drain = () => { while (qn > 0) { inq[q[qh]] = 0; qh = (qh + 1) % cap; qn--; } };
    for (const s of seeds) push(s);
    while (qn > 0) {
      const li = q[qh]; qh = (qh + 1) % cap; qn--; inq[li] = 0;
      const isRow = li < h;
      const idx = isRow ? li : li - h;
      const L = isRow ? w : h;
      const unk = isRow ? this.rowUnk[idx] : this.colUnk[idx];
      const line = isRow ? this.gatherRow(idx) : this.gatherCol(idx);
      if (unk === 0) {
        const clue = isRow ? rows[idx] : cols[idx];
        let ci = 0, run = 0, bad = false;
        for (let t = 0; t <= L; t++) {
          if (t < L && line[t] === F) run++;
          else if (run > 0) { if (clue[ci++] !== run) { bad = true; break; } run = 0; }
        }
        if (bad || ci !== clue.length) { drain(); this.conflictLine = li; return 'contradiction'; }
        continue;
      }
      const tot = this.dp.analyzeFast(line, isRow ? rows[idx] : cols[idx], work);
      if (tot < 0) { drain(); this.conflictLine = li; return 'contradiction'; }
      for (let t = 0; t < L; t++) {
        const o = this.dp.out[t];
        if (o !== line[t]) {
          const cell = isRow ? idx * w + t : t * w + idx;
          this.setCell(cell, o);
          if (this.reasonLine) this.reasonLine[cell] = li;
          push(isRow ? h + t : t);
        }
      }
      if (work.cost > work.limit) { drain(); return 'stuck'; }
    }
    return this.unknowns === 0 ? 'solved' : 'stuck';
  }
  allSeeds() {
    const { w, h } = this.p;
    const s = [];
    for (let y = 0; y < h; y++) s.push(y);
    for (let x = 0; x < w; x++) s.push(h + x);
    return s;
  }
  ensureStats(work) {
    const { w, h, rows, cols } = this.p;
    for (let y = 0; y < h; y++) if (this.statDirtyR[y] && this.rowUnk[y] > 0) {
      const tot = this.dp.analyze(this.gatherRow(y), rows[y], work);
      if (tot < 0) return false;
      this.rowTotal[y] = tot; this.rowProb[y].set(this.dp.prob.subarray(0, w)); this.statDirtyR[y] = 0;
    }
    for (let x = 0; x < w; x++) if (this.statDirtyC[x] && this.colUnk[x] > 0) {
      const tot = this.dp.analyze(this.gatherCol(x), cols[x], work);
      if (tot < 0) return false;
      this.colTotal[x] = tot; this.colProb[x].set(this.dp.prob.subarray(0, h)); this.statDirtyC[x] = 0;
    }
    return true;
  }
  // Trial one cell=value with propagation on the trail. Returns {status, settled: [[cell,val],...]}.
  trial(cell, val, work) {
    const { w, h } = this.p;
    const mark = this.trailLen;
    this.setCell(cell, val);
    const st = this.propagate(work, [(cell / w) | 0, h + (cell % w)]);
    const settled = [];
    for (let i = mark; i < this.trailLen; i++) settled.push([this.trail[i], this.g[this.trail[i]]]);
    this.undoTo(mark);
    return { status: st, settled };
  }
  // Probing pass: trial candidate cells both ways; fix contradictions/agreements for real.
  // Fills this.gainF/gainE maps (cell -> settled count) for branching. Returns status.
  probeInit() {
    const n = this.p.w * this.p.h;
    this.pCacheDepth = new Int32Array(n * 2).fill(-1); // decision depth at contradiction
    this.pCacheSig = new Int32Array(n * 2).fill(-1);   // path signature at that depth
    this.pathSig = new Int32Array(8192);
    this.depth = 0;
    this.gainF = new Int32Array(n);
    this.gainE = new Int32Array(n);
    this.probedAt = new Int32Array(n).fill(-1); // trailLen when gains computed
  }
  cacheValid(cell, side) {
    const d = this.pCacheDepth[cell * 2 + side];
    return d >= 0 && d <= this.depth && this.pathSig[d] === this.pCacheSig[cell * 2 + side];
  }
  // Probe candidates; returns 'solved'|'contradiction'|'stuck'. Fills gainF/gainE for probed cells.
  probePass2(work, rng, maxProbes) {
    const { w, h } = this.p;
    if (!this.ensureStats(work)) return 'contradiction';
    // candidate cells: unknowns in lines with smallest placement totals
    const cand = [];
    const lineOrder = [];
    for (let y = 0; y < h; y++) if (this.rowUnk[y] > 0) lineOrder.push([this.rowTotal[y], y]);
    for (let x = 0; x < w; x++) if (this.colUnk[x] > 0) lineOrder.push([this.colTotal[x], h + x]);
    lineOrder.sort((a, b) => a[0] - b[0]);
    const seenC = new Set();
    for (const [, id] of lineOrder) {
      if (cand.length >= maxProbes * 2) break;
      const isRow = id < h, idx = isRow ? id : id - h, L = isRow ? w : h;
      for (let t = 0; t < L; t++) {
        const cell = isRow ? idx * w + t : t * w + idx;
        if (this.g[cell] === U && !seenC.has(cell)) { seenC.add(cell); cand.push(cell); }
      }
    }
    // order candidates by entropy (marginal near 0.5 first) + activity
    const scored = cand.map((cell) => {
      const x = cell % w, y = (cell / w) | 0;
      const pr = this.rowProb[y][x], pc = this.colProb[x][y];
      const m = (pr * pc) / (pr * pc + (1 - pr) * (1 - pc) + 1e-12);
      return [Math.abs(m - 0.5) - Math.min(0.3, this.activity[cell] * 0.01), cell];
    }).sort((a, b) => a[0] - b[0]);
    let probes = 0;
    let progress = true;
    while (progress && probes < maxProbes) {
      progress = false;
      for (const [, cell] of scored) {
        if (probes >= maxProbes) break;
        if (this.g[cell] !== U) continue;
        if (this.probedAt[cell] === this.trailLen) continue;
        probes++;
        this.probedAt[cell] = this.trailLen;
        const x = cell % w, y = (cell / w) | 0;
        let settledF = null, settledE = null;
        let contraF = this.cacheValid(cell, 1), contraE = this.cacheValid(cell, 0);
        if (!contraF) {
          const r = this.trial(cell, F, work);
          if (r.status === 'contradiction') { contraF = true; this.pCacheDepth[cell * 2 + 1] = this.depth; this.pCacheSig[cell * 2 + 1] = this.pathSig[this.depth]; }
          else settledF = r.settled;
        }
        if (!contraE) {
          const r = this.trial(cell, E, work);
          if (r.status === 'contradiction') { contraE = true; this.pCacheDepth[cell * 2] = this.depth; this.pCacheSig[cell * 2] = this.pathSig[this.depth]; }
          else settledE = r.settled;
        }
        if (contraF && contraE) return 'contradiction';
        this.gainF[cell] = settledF ? settledF.length : 0;
        this.gainE[cell] = settledE ? settledE.length : 0;
        if (contraF || contraE) {
          const val = contraF ? E : F;
          this.setCell(cell, val);
          const st = this.propagate(work, [y, h + x]);
          if (st === 'contradiction') return 'contradiction';
          if (st === 'solved') return 'solved';
          progress = true;
          continue;
        }
        // agreement fixing
        if (settledF && settledE) {
          const mapE = new Map(settledE);
          let fixed = 0;
          const seeds = [];
          for (const [c2, v2] of settledF) {
            if (mapE.get(c2) === v2 && this.g[c2] === U) {
              this.setCell(c2, v2);
              seeds.push((c2 / w) | 0, h + (c2 % w));
              fixed++;
            }
          }
          if (fixed) {
            const st = this.propagate(work, seeds);
            if (st === 'contradiction') return 'contradiction';
            if (st === 'solved') return 'solved';
            progress = true;
          }
        }
        if (work.cost > work.limit) return 'stuck';
      }
    }
    return this.unknowns === 0 ? 'solved' : 'stuck';
  }
  // propagate with an initial forced cell (helper): set cell then propagate
  // (uses existing propagate with seeds after setting)
  solveProbe(work, rng, nodeLimit) {
    this.probeInit();
    const { w, h } = this.p;
    let nodes = 0;
    const rec = () => {
      if (work.cost > work.limit || nodes > nodeLimit) return null;
      const maxProbes = this.unknowns < 500 ? 400 : this.depth < 6 ? 160 : 70;
      const st = this.probePass2(work, rng, maxProbes);
      if (st === 'solved') return this.g.slice();
      if (st === 'contradiction') return null;
      if (work.cost > work.limit) return null;
      if (!this.ensureStats(work)) return null;
      // choose branch cell: max min(gainF,gainE), then entropy, then activity
      let bestCell = -1, bestScore = -Infinity, bestVal = F;
      work.cost += this.unknowns;
      for (let cell = 0; cell < w * h; cell++) {
        if (this.g[cell] !== U) continue;
        const x = cell % w, y = (cell / w) | 0;
        const pr = this.rowProb[y][x], pc = this.colProb[x][y];
        const m = (pr * pc) / (pr * pc + (1 - pr) * (1 - pc) + 1e-12);
        const gF = this.probedAt[cell] >= 0 ? this.gainF[cell] : 0;
        const gE = this.probedAt[cell] >= 0 ? this.gainE[cell] : 0;
        const score = Math.min(gF, gE) * 8 + (gF + gE) + (1 - Math.abs(m - 0.5) * 2) * 6 + Math.min(10, this.activity[cell]) + rng() * 0.5;
        if (score > bestScore) { bestScore = score; bestCell = cell; bestVal = m >= 0.5 ? F : E; }
      }
      if (bestCell < 0) return this.unknowns === 0 ? this.g.slice() : null;
      const x = bestCell % w, y = (bestCell / w) | 0;
      for (let side = 0; side < 2; side++) {
        nodes++;
        const mark = this.trailLen;
        const val = side === 0 ? bestVal : (bestVal === F ? E : F);
        this.depth++;
        this.pathSig[this.depth] = bestCell * 2 + (val === F ? 1 : 0);
        this.setCell(bestCell, val);
        const st2 = this.propagate(work, [y, h + x]);
        if (st2 === 'solved') return this.g.slice();
        if (st2 === 'stuck') {
          if (this.unknowns < this.minUnk) { this.minUnk = this.unknowns; if (this.onNode) this.onNode(nodes, this.unknowns, work.cost); }
          const r = rec();
          if (r) return r;
        } else {
          this.activity[bestCell] += 2;
          this.pCacheDepth[bestCell * 2 + (val === F ? 1 : 0)] = this.depth - 1;
          this.pCacheSig[bestCell * 2 + (val === F ? 1 : 0)] = this.pathSig[this.depth - 1];
        }
        this.undoTo(mark);
        this.depth--;
        if (work.cost > work.limit || nodes > nodeLimit) return null;
      }
      return null;
    };
    const g = rec();
    this.lastNodes = nodes;
    return g;
  }
// ---------- BP-guided DFS ----------
  bpInit() {
    const n = this.p.w * this.p.h;
    this.rowMsg = new Float64Array(n);
    this.colMsg = new Float64Array(n);
    this.bpF = new Float64Array(80 * 80);
    this.bpB = new Float64Array(80 * 80);
    this.bpWp = new Float64Array(128);
    this.bpE = new Int32Array(128);
    this.bpM = new Float64Array(128);
    this.bpLine = new Int8Array(128);
    this.bpWt = new Float64Array(128);
    this.bpMarg = new Float64Array(128);
    this.bpQueueInit();
  }
  // Weighted line marginals; wt[i] = log-odds prior for filled. Returns false on contradiction.
  lineMarginals(line, clue, wt, out, work) {
    const L = line.length, k = clue.length, W = L + 1;
    work.cost += (L + 1) * (k + 1) * 6;
    const NEG = -1e18;
    const lse = (a, b) => { if (a === NEG) return b; if (b === NEG) return a; const m = Math.max(a, b); return m + Math.log(Math.exp(a - m) + Math.exp(b - m)); };
    const fwd = this.bpF, bwd = this.bpB, wp = this.bpWp, ePre = this.bpE, M = this.bpM;
    wp[0] = 0;
    for (let i = 0; i < L; i++) wp[i + 1] = wp[i] + wt[i];
    ePre[0] = 0;
    for (let i = 0; i < L; i++) ePre[i + 1] = ePre[i] + (line[i] === E ? 1 : 0);
    for (let i = 0; i <= L; i++) {
      let ok = true;
      for (let t = 0; t < i; t++) if (line[t] === F) { ok = false; break; }
      fwd[i] = ok ? 0 : NEG;
    }
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], jW = j * W, pW = (j - 1) * W;
      fwd[jW] = NEG;
      for (let i = 1; i <= L; i++) {
        let v = line[i - 1] !== F ? fwd[jW + i - 1] : NEG;
        const s = i - len;
        if (s >= 0 && ePre[i] - ePre[s] === 0) {
          const before = j === 1 ? fwd[s] : (s >= 1 && line[s - 1] !== F ? fwd[pW + s - 1] : NEG);
          if (before !== NEG) v = lse(v, before + (wp[i] - wp[s]));
        }
        fwd[jW + i] = v;
      }
    }
    const logZ = fwd[k * W + L];
    if (logZ === NEG) return false;
    for (let i = 0; i <= L; i++) {
      let ok = true;
      for (let t = i; t < L; t++) if (line[t] === F) { ok = false; break; }
      bwd[k * W + i] = ok ? 0 : NEG;
    }
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j], jW = j * W, nW = (j + 1) * W;
      bwd[jW + L] = NEG;
      for (let i = L - 1; i >= 0; i--) {
        let v = line[i] !== F ? bwd[jW + i + 1] : NEG;
        const e = i + len;
        if (e <= L && ePre[e] - ePre[i] === 0) {
          const aft = j === k - 1 ? bwd[k * W + e] : (e < L && line[e] !== F ? bwd[nW + e + 1] : NEG);
          if (aft !== NEG) v = lse(v, aft + (wp[e] - wp[i]));
        }
        bwd[jW + i] = v;
      }
    }
    for (let i = 0; i < L; i++) out[i] = line[i] === F ? 1 : 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        const e = s + len;
        if (ePre[e] - ePre[s] !== 0) { M[s] = 0; continue; }
        const before = j === 0 ? fwd[s] : (s >= 1 && line[s - 1] !== F ? fwd[j * W + s - 1] : NEG);
        const after = j === k - 1 ? bwd[k * W + e] : (e < L && line[e] !== F ? bwd[(j + 1) * W + e + 1] : NEG);
        M[s] = (before === NEG || after === NEG) ? 0 : Math.exp(before + (wp[e] - wp[s]) + after - logZ);
      }
      let win = 0;
      for (let i = 0; i < L; i++) {
        if (i <= L - len) win += M[i];
        if (i - len >= 0) win -= M[i - len];
        if (line[i] === U) out[i] += win;
      }
    }
    return true;
  }
  bpRounds(rounds, damping, work) {
    const { w, h, rows, cols } = this.p;
    const line = this.bpLine, wt = this.bpWt, marg = this.bpMarg;
    const logit = (p) => { p = Math.min(1 - 1e-9, Math.max(1e-9, p)); return Math.log(p / (1 - p)); };
    const clip = (v) => Math.max(-14, Math.min(14, v));
    for (let r = 0; r < rounds; r++) {
      let maxChange = 0;
      for (let y = 0; y < h; y++) {
        for (let x = 0; x < w; x++) { const c = y * w + x; line[x] = this.g[c]; wt[x] = this.colMsg[c]; }
        if (!this.lineMarginals(line.subarray(0, w), rows[y], wt.subarray(0, w), marg, work)) return false;
        for (let x = 0; x < w; x++) {
          const c = y * w + x;
          if (this.g[c] !== U) continue;
          const nv = clip(damping * this.rowMsg[c] + (1 - damping) * (logit(marg[x]) - this.colMsg[c]));
          const ch = Math.abs(nv - this.rowMsg[c]); if (ch > maxChange) maxChange = ch;
          this.rowMsg[c] = nv;
        }
      }
      for (let x = 0; x < w; x++) {
        for (let y = 0; y < h; y++) { const c = y * w + x; line[y] = this.g[c]; wt[y] = this.rowMsg[c]; }
        if (!this.lineMarginals(line.subarray(0, h), cols[x], wt.subarray(0, h), marg, work)) return false;
        for (let y = 0; y < h; y++) {
          const c = y * w + x;
          if (this.g[c] !== U) continue;
          const nv = clip(damping * this.colMsg[c] + (1 - damping) * (logit(marg[y]) - this.rowMsg[c]));
          const ch = Math.abs(nv - this.colMsg[c]); if (ch > maxChange) maxChange = ch;
          this.colMsg[c] = nv;
        }
      }
      if (work.cost > work.limit) return true;
      if (maxChange < 0.005 && r >= 3) break;
    }
    return true;
  }
  bpDfs(work, rng, nodeLimit) {
    this.bpInit();
    const { w, h } = this.p;
    let nodes = 0;
    if (!this.bpRounds(20, 0.45, work)) return null;
    const rec = (depth) => {
      if (work.cost > work.limit || nodes > nodeLimit) return null;
      if (this.unknowns === 0) return this.g.slice();
      const saveR = this.rowMsg.slice(), saveC = this.colMsg.slice();
      if (!this.bpQueue(work, 500, 0.45)) { this.rowMsg.set(saveR); this.colMsg.set(saveC); return null; }
      let bestC = -1, bestB = -1, bestVal = F;
      work.cost += this.unknowns;
      for (let c = 0; c < w * h; c++) {
        if (this.g[c] !== U) continue;
        const b = this.rowMsg[c] + this.colMsg[c] + Math.min(3, this.activity[c] * 0.05) * (this.rowMsg[c] + this.colMsg[c] >= 0 ? 1 : -1) + rng() * 0.02;
        const ab = Math.abs(b);
        if (ab > bestB) { bestB = ab; bestC = c; bestVal = b >= 0 ? F : E; }
      }
      if (bestC < 0) return this.unknowns === 0 ? this.g.slice() : null;
      const x = bestC % w, y = (bestC / w) | 0;
      for (let side = 0; side < 2; side++) {
        nodes++;
        const mark = this.trailLen;
        const val = side === 0 ? bestVal : (bestVal === F ? E : F);
        this.setCell(bestC, val);
        const st = this.propagate(work, [y, h + x]);
        if (st === 'solved') return this.g.slice();
        if (st === 'stuck') {
          if (this.unknowns < this.minUnk) { this.minUnk = this.unknowns; if (this.onNode) this.onNode(nodes, this.unknowns, work.cost); }
          const r = rec(depth + 1);
          if (r) return r;
        } else {
          this.activity[bestC] += 2;
        }
        this.undoTo(mark);
        this.rowMsg.set(saveR); this.colMsg.set(saveC);
        if (work.cost > work.limit || nodes > nodeLimit) return null;
      }
      return null;
    };
    const g = rec(0);
    this.lastNodes = nodes;
    return g;
  }

  // BP-guided iterative DFS with conflict-directed backjumping and periodic BP refresh.
  solveBP(work, rng, nodeLimit, opts = {}) {
    this.bpInit();
    const { w, h } = this.p;
    const refreshEvery = opts.refreshEvery ?? 250;
    const noise = opts.noise ?? 0.05;
    const bpRounds0 = opts.bpRounds0 ?? 20;
    const damping = opts.damping ?? 0.55;
    let nodes = 0;
    this.depthOf = new Int32Array(w * h);
    this.reasonLine = new Int32Array(w * h).fill(-1);
    this.trailPos = new Int32Array(w * h).fill(-1);
    this.curDepth = 0;
    this.probeInit();
    this.conflictNogood = -1;
    this.conflictLine = -1;
    const nogoods = this._nogoods ?? (this._nogoods = []);
    const ngWatch = this._ngWatch ?? (this._ngWatch = new Map());
    const litOf = (cell, val) => cell * 2 + (val === F ? 1 : 0);
    const addNogood = (lits) => {
      if (!lits.length || lits.length > 40) return;
      const id = nogoods.length;
      nogoods.push({ lits: Int32Array.from(lits) });
      for (const lit of lits) { if (!ngWatch.has(lit)) ngWatch.set(lit, []); ngWatch.get(lit).push(id); }
    };
    // Nogood unit propagation over trail cells from index `from`. Returns 'ok'|'solved'|'contradiction'.
    const ngPropagate = (from) => {
      let idx = from;
      while (true) {
        let asserted = false;
        while (idx < this.trailLen) {
          const cell = this.trail[idx++];
          const list = ngWatch.get(litOf(cell, this.g[cell]));
          if (!list) continue;
          for (const id of list) {
            const lits = nogoods[id].lits;
            let unassigned = -1, allTrue = true;
            for (const lit of lits) {
              const c = lit >> 1, v = (lit & 1) ? F : E;
              if (this.g[c] === U) { if (unassigned >= 0) { allTrue = false; break; } unassigned = lit; }
              else if (this.g[c] !== v) { allTrue = false; break; }
            }
            if (!allTrue) continue;
            if (unassigned < 0) { this.conflictNogood = id; this.conflictLine = -1; return 'contradiction'; }
            const uc = unassigned >> 1, uv = (unassigned & 1) ? F : E;
            this.setCell(uc, uv === F ? E : F);
            this.reasonLine[uc] = -3 - id;
            asserted = true;
          }
        }
        if (!asserted) return 'ok';
        const seeds = [];
        for (let i = from; i < this.trailLen; i++) { const c = this.trail[i]; seeds.push((c / w) | 0, h + (c % w)); }
        const st2 = this.propagate(work, seeds);
        if (st2 === 'solved') return 'solved';
        if (st2 === 'contradiction') { this.conflictNogood = -1; return 'contradiction'; }
      }
    };
    // returns: -1 ok, >=0 nogood id violated, or forces a cell via out param
    const ngCheck = (cell, val) => {
      const list = ngWatch.get(litOf(cell, val));
      if (!list) return -1;
      for (const id of list) {
        const lits = nogoods[id].lits;
        let allTrue = true;
        for (const lit of lits) {
          const c = lit >> 1, v = (lit & 1) ? F : E;
          if (this.g[c] !== v) { allTrue = false; break; }
        }
        if (allTrue) return id;
      }
      return -1;
    };
    if (opts.msgNoise) for (let c = 0; c < w * h; c++) { this.rowMsg[c] = (rng() - 0.5) * opts.msgNoise; this.colMsg[c] = (rng() - 0.5) * opts.msgNoise; }
    if (opts.consensus) {
      const K = opts.consensus, cRounds = opts.consensusRounds ?? 24;
      const sumB = new Float64Array(w * h);
      for (let k = 0; k < K; k++) {
        this.rowMsg.fill(0); this.colMsg.fill(0);
        if (k > 0) for (let c = 0; c < w * h; c++) { this.rowMsg[c] = (rng() - 0.5) * 4; this.colMsg[c] = (rng() - 0.5) * 4; }
        if (!this.bpRounds(cRounds, damping, work)) return null;
        for (let c = 0; c < w * h; c++) sumB[c] += this.rowMsg[c] + this.colMsg[c];
        if (work.cost > work.limit) return null;
      }
      for (let c = 0; c < w * h; c++) { this.rowMsg[c] = sumB[c] / K / 2; this.colMsg[c] = sumB[c] / K / 2; }
    } else if (!this.bpRounds(bpRounds0, damping, work)) return null;
    let order = [];
    let oi = 0;
    let sinceRefresh = 0;
    const rebuildOrder = () => {
      order = [];
      for (let c = 0; c < w * h; c++) if (this.g[c] === U) order.push(c);
      order.sort((a, b) => {
        const ba = Math.abs(this.rowMsg[a] + this.colMsg[a]) + Math.min(4, this.activity[a] * 0.1) + rng() * noise;
        const bb = Math.abs(this.rowMsg[b] + this.colMsg[b]) + Math.min(4, this.activity[b] * 0.1) + rng() * noise;
        return bb - ba;
      });
      oi = 0;
      sinceRefresh = 0;
    };
    rebuildOrder();
    const stack = []; // {cell, side, mark, val, cset:Set<depth>}
    const beliefVal = (c) => (this.rowMsg[c] + this.colMsg[c] >= 0 ? F : E);
    const conflictDepths = () => {
      const set = new Set();
      const li = this.conflictLine;
      const cur = stack.length;
      const seen = new Set();
      const queue = [];
      if (this.conflictNogood >= 0) {
        for (const lit of nogoods[this.conflictNogood].lits ?? nogoods[this.conflictNogood]) {
          const cell = lit >> 1;
          if (!seen.has(cell)) { seen.add(cell); queue.push(cell); }
        }
      } else if (li === undefined || li < 0) return set;
      const addLineCells = (lineId, beforePos) => {
        const isRow = lineId < h, idx = isRow ? lineId : lineId - h, L = isRow ? w : h;
        for (let t = 0; t < L; t++) {
          const cell = isRow ? idx * w + t : t * w + idx;
          if (this.g[cell] !== U && !seen.has(cell) && this.trailPos[cell] < beforePos) { seen.add(cell); queue.push(cell); }
        }
      };
      addLineCells(li, Infinity);
      while (queue.length) {
        const cell = queue.pop();
        const d = this.depthOf[cell];
        this.activity[cell] += 0.3;
        if (d > 0 && d < cur) { set.add(d); continue; }
        if (d === cur && this.reasonLine[cell] >= 0) addLineCells(this.reasonLine[cell], this.trailPos[cell]);
        else if (d === cur && this.reasonLine[cell] <= -3) {
          const ng = nogoods[-3 - this.reasonLine[cell]];
          for (const lit of (ng.lits ?? ng)) { const cc = lit >> 1; if (cc !== cell && !seen.has(cc) && this.trailPos[cc] < this.trailPos[cell]) { seen.add(cc); queue.push(cc); } }
        }
      }
      return set;
    };
    while (true) {
      if (this.unknowns === 0) return this.g.slice();
      if (work.cost > work.limit || nodes > nodeLimit) { this.lastNodes = nodes; return null; }
      while (oi < order.length && this.g[order[oi]] !== U) oi++;
      if (oi >= order.length) {
        if (this.unknowns === 0) return this.g.slice();
        this.bpRounds(5, 0.5, work);
        rebuildOrder();
        if (order.length === 0) return this.unknowns === 0 ? this.g.slice() : null;
        continue;
      }
      const cell = order[oi];
      let val = beliefVal(cell);
      let presetSide = 0;
      if (opts.trialValue) {
        const tF = this.trial(cell, F, work);
        const tE = this.trial(cell, E, work);
        if (tF.status === 'contradiction' && tE.status === 'contradiction') {
          // current assignment contradictory: force CBJ via fake contradiction
          this.conflictLine = -1; this.conflictNogood = -1;
          stack.push({ cell, side: 1, mark: this.trailLen, val: F, cset: new Set() });
          this.curDepth = stack.length;
          this.setCell(cell, E);
          this.reasonLine[cell] = -1;
          nodes++;
          let st = this.propagate(work, [(cell / w) | 0, h + (cell % w)]);
          // propagate will likely contradict or not; treat contradiction via CBJ below by falling through
          if (st === 'solved') return this.g.slice();
          if (st === 'stuck') continue;
          // contradiction: run CBJ
          let cset = conflictDepths();
          let resolved = false;
          while (stack.length) {
            const fr = stack[stack.length - 1];
            for (const d of cset) if (d < stack.length) fr.cset.add(d);
            if (fr.side === 0) {
              fr.side = 1; nodes++;
              this.undoTo(fr.mark); this.curDepth = stack.length;
              const v2 = fr.val === F ? E : F;
              this.activity[fr.cell] += 1;
              this.setCell(fr.cell, v2); this.reasonLine[fr.cell] = -1;
              st = this.propagate(work, [(fr.cell / w) | 0, h + (fr.cell % w)]);
              if (st === 'solved') return this.g.slice();
              if (st === 'stuck') { resolved = true; break; }
              cset = conflictDepths(); continue;
            }
            if (!fr.cset.size) { stack.pop(); this.undoTo(fr.mark); cset = new Set(); continue; }
            const target = Math.max(...fr.cset);
            const merged = new Set(fr.cset);
            while (stack.length > target) { const pf = stack.pop(); this.undoTo(pf.mark); this.activity[pf.cell] += 1; for (const d of pf.cset) merged.add(d); }
            if (!stack.length) break;
            cset = merged;
          }
          if (!resolved) { this.lastNodes = nodes; return null; }
          continue;
        }
        if (tF.status === 'contradiction') { val = E; presetSide = 1; }
        else if (tE.status === 'contradiction') { val = F; presetSide = 1; }
        else val = tF.settled.length >= tE.settled.length ? F : E;
      }
      const mark = this.trailLen;
      stack.push({ cell, side: presetSide, mark, val: presetSide ? (val === F ? E : F) : val, cset: new Set() });
      this.curDepth = stack.length;
      nodes++;
      sinceRefresh++;
      this.setCell(cell, val);
      this.reasonLine[cell] = -1;
      let st = this.propagate(work, [(cell / w) | 0, h + (cell % w)]);
      if (st === 'solved') return this.g.slice();
      if (st === 'stuck') {
        const ngRes = ngPropagate(mark);
        if (ngRes === 'contradiction') st = 'contradiction';
        else if (ngRes === 'solved') return this.g.slice();
      }
      if (st === 'stuck') {
        if (this.unknowns < this.minUnk) { this.minUnk = this.unknowns; if (this.onNode) this.onNode(nodes, this.unknowns, work.cost); }
        if (sinceRefresh >= refreshEvery) {
          if (opts.freshRefresh) { this.rowMsg.fill(0); this.colMsg.fill(0); this.bpAllDirty = true; this.bpQueue(work, (opts.refreshRounds ?? 16) * (w + h), damping); }
          else this.bpQueue(work, (opts.refreshRounds ?? 4) * (w + h), 0.5);
          rebuildOrder();
        }
        if (nodes > 0 && nodes % 800 === 0) {
          const pst = this.probePass2(work, rng, 120);
          if (pst === 'solved') return this.g.slice();
          if (pst === 'contradiction') {
            // treat as contradiction at current frame: flip via CBJ path
            this.conflictLine = -1; this.conflictNogood = -1;
            // fall through to CBJ by simulating contradiction: use generic conflict set = current depth only
            let cset = new Set();
            let resolved = false;
            while (stack.length) {
              const fr = stack[stack.length - 1];
              for (const d of cset) if (d < stack.length) fr.cset.add(d);
              if (fr.side === 0) {
                fr.side = 1;
                nodes++;
                this.undoTo(fr.mark);
                this.curDepth = stack.length;
                const v2 = fr.val === F ? E : F;
                this.activity[fr.cell] += 1;
                this.setCell(fr.cell, v2);
                this.reasonLine[fr.cell] = -1;
                st = this.propagate(work, [(fr.cell / w) | 0, h + (fr.cell % w)]);
                if (st === 'solved') return this.g.slice();
                if (st === 'stuck') { resolved = true; break; }
                cset = conflictDepths();
                continue;
              }
              if (!fr.cset.size) { stack.pop(); this.undoTo(fr.mark); cset = new Set(); continue; }
              const target = Math.max(...fr.cset);
              const merged = new Set(fr.cset);
              while (stack.length > target) { const pf = stack.pop(); this.undoTo(pf.mark); this.activity[pf.cell] += 1; for (const d of pf.cset) merged.add(d); }
              if (!stack.length) break;
              cset = merged;
            }
            if (!resolved) { this.lastNodes = nodes; return null; }
            continue;
          }
          rebuildOrder();
        }
        continue;
      }
      // contradiction: textbook CBJ
      let cset = conflictDepths();
      let resolved = false;
      while (stack.length) {
        const fr = stack[stack.length - 1];
        for (const d of cset) if (d < stack.length) fr.cset.add(d);
        if (fr.side === 0) {
          fr.side = 1;
          nodes++;
          this.undoTo(fr.mark);
          this.curDepth = stack.length;
          const v2 = fr.val === F ? E : F;
          this.activity[fr.cell] += 1;
          this.setCell(fr.cell, v2);
          this.reasonLine[fr.cell] = -1;
          st = this.propagate(work, [(fr.cell / w) | 0, h + (fr.cell % w)]);
          if (st === 'solved') return this.g.slice();
          if (st === 'stuck') {
            const ngRes = ngPropagate(fr.mark);
            if (ngRes === 'solved') return this.g.slice();
            if (ngRes === 'contradiction') { cset = conflictDepths(); continue; }
            resolved = true; break;
          }
          cset = conflictDepths();
          continue;
        }
        // frame exhausted: record nogood from conflict set, then jump
        if (fr.cset.size) {
          const lits = [];
          for (const d of fr.cset) { const f2 = stack[d - 1]; if (f2) lits.push(litOf(f2.cell, f2.side === 0 ? f2.val : (f2.val === F ? E : F))); }
          addNogood(lits);
        }
        if (!fr.cset.size) {
          stack.pop();
          this.undoTo(fr.mark);
          cset = new Set();
          continue;
        }
        const target = Math.max(...fr.cset);
        const merged = new Set(fr.cset);
        while (stack.length > target) {
          const pf = stack.pop();
          this.undoTo(pf.mark);
          this.activity[pf.cell] += 1;
          for (const d of pf.cset) merged.add(d);
        }
        if (!stack.length) break;
        cset = merged;
        if (work.cost > work.limit || nodes > nodeLimit) { this.lastNodes = nodes; return null; }
      }
      if (!resolved) { this.lastNodes = nodes; return null; }
      if (nodes % 40 === 0) { this.bpRounds(3, 0.5, work); rebuildOrder(); }
    }
  }
// Queue-based incremental BP: only recompute lines whose input messages changed.
  bpQueueInit() {
    const { w, h } = this.p;
    this.bpQ = new Int32Array(w + h);
    this.bpInQ = new Uint8Array(w + h);
    this.bpAllDirty = true;
    this.bpDirtyR = new Uint8Array(h);
    this.bpDirtyC = new Uint8Array(w);
  }
  bpQueue(work, maxUpdates, damping = 0.45) {
    const { w, h, rows, cols } = this.p;
    const line = this.bpLine, wt = this.bpWt, marg = this.bpMarg;
    const logit = (p) => { p = Math.min(1 - 1e-9, Math.max(1e-9, p)); return Math.log(p / (1 - p)); };
    const clip = (v) => Math.max(-14, Math.min(14, v));
    const q = this.bpQ, inq = this.bpInQ, cap = q.length;
    let qh = 0, qt = 0, qn = 0;
    const push = (li) => { if (!inq[li]) { inq[li] = 1; q[qt] = li; qt = (qt + 1) % cap; qn++; } };
    if (this.bpAllDirty) { for (let li = 0; li < w + h; li++) push(li); this.bpAllDirty = false; }
    else {
      for (let y = 0; y < h; y++) if (this.statDirtyR[y]) push(y);
      for (let x = 0; x < w; x++) if (this.statDirtyC[x]) push(h + x);
    }
    let updates = 0;
    while (qn > 0 && updates < maxUpdates) {
      const li = q[qh]; qh = (qh + 1) % cap; qn--; inq[li] = 0;
      updates++;
      const isRow = li < h, idx = isRow ? li : li - h, L = isRow ? w : h;
      for (let t = 0; t < L; t++) { const c = isRow ? idx * w + t : t * w + idx; line[t] = this.g[c]; wt[t] = isRow ? this.colMsg[c] : this.rowMsg[c]; }
      if (!this.lineMarginals(line.subarray(0, L), isRow ? rows[idx] : cols[idx], wt.subarray(0, L), marg, work)) {
        while (qn > 0) { inq[q[qh]] = 0; qh = (qh + 1) % cap; qn--; }
        return false;
      }
      for (let t = 0; t < L; t++) {
        const c = isRow ? idx * w + t : t * w + idx;
        if (this.g[c] !== U) continue;
        const inp = isRow ? this.colMsg[c] : this.rowMsg[c];
        const nv = clip(damping * (isRow ? this.rowMsg[c] : this.colMsg[c]) + (1 - damping) * (logit(marg[t]) - inp));
        const old = isRow ? this.rowMsg[c] : this.colMsg[c];
        if (isRow) this.rowMsg[c] = nv; else this.colMsg[c] = nv;
        if (Math.abs(nv - old) > 0.02) push(isRow ? h + t : t);
      }
      if (work.cost > work.limit) break;
    }
    while (qn > 0) { inq[q[qh]] = 0; qh = (qh + 1) % cap; qn--; }
    return true;
  }
}

function verifyGrid(p, g) {
  const { w, h, rows, cols } = p;
  const clueOf = (get, n) => { const o = []; let r = 0; for (let i = 0; i < n; i++) { if (get(i) === F) r++; else if (r) { o.push(r); r = 0; } } if (r) o.push(r); return o; };
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < h; y++) if (!eq(clueOf((x) => g[y * w + x], w), rows[y])) return false;
  for (let x = 0; x < w; x++) if (!eq(clueOf((y) => g[y * w + x], h), cols[x])) return false;
  return true;
}

function solveExact(p, work, rng, phase) {
  const S = new Solver(p);
  const st = S.propagate(work, S.allSeeds());
  if (st === 'solved') return S.g.slice();
  if (st === 'contradiction') return null;
  const nodeLimits = [40, 120, 400, 1500, 6000, 25000];
  for (let r = 0; r < nodeLimits.length; r++) {
    if (work.cost > work.limit) break;
    const mark = S.trailLen;
    const g = S.dfsLine(work, rng, nodeLimits[r], phase);
    if (g && verifyGrid(p, g)) return g;
    S.undoTo(mark);
    for (let i = 0; i < S.activity.length; i++) S.activity[i] *= 0.7;
  }
  return null;
}

class LocalSearch {
  constructor(p) {
    this.p = p;
    const { w, h } = p;
    this.g = new Uint8Array(w * h);
    const maxK = Math.max(1, ...p.rows.map((c) => c.length), ...p.cols.map((c) => c.length));
    this.dd = new DistDP(Math.max(w, h), maxK);
    this.lb = new Uint8Array(Math.max(w, h));
    this.rowDist = new Float64Array(h);
    this.colDist = new Float64Array(w);
    this.rowC0 = Array.from({ length: h }, () => new Float64Array(w));
    this.rowC1 = Array.from({ length: h }, () => new Float64Array(w));
    this.colC0 = Array.from({ length: w }, () => new Float64Array(h));
    this.colC1 = Array.from({ length: w }, () => new Float64Array(h));
    this.rowW = new Float64Array(h).fill(1);
    this.colW = new Float64Array(w).fill(1);
    this.tabu = new Int32Array(w * h).fill(-1e9);
    this.total = 0;
    this.pf = new Float64Array((maxK + 1) * (Math.max(w, h) + 1));
    this.wp = new Float64Array(Math.max(w, h) + 1);
  }
  gatherRow(y) { const { w } = this.p; for (let x = 0; x < w; x++) this.lb[x] = this.g[y * w + x]; return this.lb.subarray(0, w); }
  gatherCol(x) { const { w, h } = this.p; for (let y = 0; y < h; y++) this.lb[y] = this.g[y * w + x]; return this.lb.subarray(0, h); }
  refreshRow(y, work) {
    const d = this.dd.analyze(this.gatherRow(y), this.p.rows[y], work);
    this.total += d - this.rowDist[y];
    this.rowDist[y] = d;
    this.rowC0[y].set(this.dd.cost0.subarray(0, this.p.w));
    this.rowC1[y].set(this.dd.cost1.subarray(0, this.p.w));
  }
  refreshCol(x, work) {
    const d = this.dd.analyze(this.gatherCol(x), this.p.cols[x], work);
    this.total += d - this.colDist[x];
    this.colDist[x] = d;
    this.colC0[x].set(this.dd.cost0.subarray(0, this.p.h));
    this.colC1[x].set(this.dd.cost1.subarray(0, this.p.h));
  }
  refreshAll(work) {
    this.total = 0;
    for (let y = 0; y < this.p.h; y++) { this.rowDist[y] = 0; this.refreshRow(y, work); }
    for (let x = 0; x < this.p.w; x++) { this.colDist[x] = 0; this.refreshCol(x, work); }
  }
  placeLine(clue, wgtLine, T, rng, out) {
    const L = wgtLine.length, k = clue.length, W = L + 1;
    const pf = this.pf, wp = this.wp;
    wp[0] = 0;
    for (let i = 0; i < L; i++) wp[i + 1] = wp[i] + wgtLine[i];
    for (let i = 0; i <= L; i++) pf[i] = 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], jW = j * W, pW = (j - 1) * W;
      pf[jW] = Infinity;
      for (let i = 1; i <= L; i++) {
        let best = pf[jW + i - 1];
        if (i >= len) {
          const before = i - len === 0 ? (j === 1 ? 0 : Infinity) : pf[pW + i - len - 1];
          const v = before + (wp[i] - wp[i - len]);
          if (v < best) best = v;
        }
        pf[jW + i] = best;
      }
    }
    let j = k, i = L;
    for (let t = 0; t < L; t++) out[t] = 0;
    while (j > 0) {
      const len = clue[j - 1], jW = j * W, pW = (j - 1) * W;
      const gapCost = i > 0 ? pf[jW + i - 1] : Infinity;
      let blockCost = Infinity;
      if (i >= len) {
        const before = i - len === 0 ? (j === 1 ? 0 : Infinity) : pf[pW + i - len - 1];
        blockCost = before + (wp[i] - wp[i - len]);
      }
      let takeBlock;
      if (blockCost === Infinity) takeBlock = false;
      else if (gapCost === Infinity) takeBlock = true;
      else if (T <= 0) takeBlock = blockCost < gapCost;
      else {
        const d = (gapCost - blockCost) / T;
        takeBlock = rng() < (d > 30 ? 1 : d < -30 ? 0 : 1 / (1 + Math.exp(-d)));
      }
      if (takeBlock) { for (let t = i - len; t < i; t++) out[t] = 1; i = i - len - 1; j--; }
      else i--;
    }
  }
  initGrid(rng, work) {
    const { w, h, rows } = this.p;
    const out = new Uint8Array(w);
    const zero = new Float64Array(w);
    for (let y = 0; y < h; y++) {
      this.placeLine(rows[y], zero, 1.0, rng, out);
      for (let x = 0; x < w; x++) this.g[y * w + x] = out[x];
    }
    this.refreshAll(work);
  }
  delta(x, y) {
    const { w } = this.p;
    const v = this.g[y * w + x];
    const dr = (v === 0 ? this.rowC1[y][x] : this.rowC0[y][x]) - 1 - this.rowDist[y];
    const dc = (v === 0 ? this.colC1[x][y] : this.colC0[x][y]) - 1 - this.colDist[x];
    return this.rowW[y] * dr + this.colW[x] * dc;
  }
  weightedTotal() {
    let s = 0;
    for (let y = 0; y < this.p.h; y++) s += this.rowW[y] * this.rowDist[y];
    for (let x = 0; x < this.p.w; x++) s += this.colW[x] * this.colDist[x];
    return s;
  }
  // Exact weighted delta of replacing row y with placement P (0/1 array length w).
  rowMoveDelta(y, P) {
    const { w } = this.p;
    let d = -this.rowW[y] * this.rowDist[y];
    for (let x = 0; x < w; x++) {
      const v = this.g[y * w + x];
      if (P[x] === v) continue;
      d += this.colW[x] * ((P[x] === 1 ? this.colC1[x][y] : this.colC0[x][y]) - 1 - this.colDist[x]);
    }
    return d;
  }
  colMoveDelta(x, P) {
    const { w, h } = this.p;
    let d = -this.colW[x] * this.colDist[x];
    for (let y = 0; y < h; y++) {
      const v = this.g[y * w + x];
      if (P[y] === v) continue;
      d += this.rowW[y] * ((P[y] === 1 ? this.rowC1[y][x] : this.rowC0[y][x]) - 1 - this.rowDist[y]);
    }
    return d;
  }
  applyRowMove(y, P, work) {
    const { w } = this.p;
    for (let x = 0; x < w; x++) if (this.g[y * w + x] !== P[x]) { this.g[y * w + x] = P[x]; this.refreshCol(x, work); }
    this.refreshRow(y, work);
  }
  applyColMove(x, P, work) {
    const { w, h } = this.p;
    for (let y = 0; y < h; y++) if (this.g[y * w + x] !== P[y]) { this.g[y * w + x] = P[y]; this.refreshRow(y, work); }
    this.refreshCol(x, work);
  }
  run(work, rng, maxSteps) {
    const { w, h, rows, cols } = this.p;
    this.initGrid(rng, work);
    let best = this.total, bestG = this.g.slice();
    let sinceImprove = 0;
    const tabuTenure = 12;
    const P = new Uint8Array(Math.max(w, h));
    const wl = new Float64Array(Math.max(w, h));
    for (let step = 0; step < maxSteps; step++) {
      if (this.total === 0) break;
      if (work.cost > work.limit) break;
      const T = Math.max(0.05, 2.5 * Math.pow(0.9995, step));
      // pick a violated line weighted by w*dist
      let pickRow = -1, pickCol = -1;
      {
        let sum = 0;
        for (let y = 0; y < h; y++) sum += this.rowW[y] * this.rowDist[y];
        for (let x = 0; x < w; x++) sum += this.colW[x] * this.colDist[x];
        let r = rng() * sum;
        for (let y = 0; y < h && pickRow < 0; y++) { r -= this.rowW[y] * this.rowDist[y]; if (r <= 0) pickRow = y; }
        if (pickRow < 0) for (let x = 0; x < w; x++) { r -= this.colW[x] * this.colDist[x]; if (r <= 0) { pickCol = x; break; } }
        if (pickRow < 0 && pickCol < 0) pickRow = 0;
      }
      const doLineMove = rng() < 0.55;
      if (doLineMove) {
        // re-place the picked line (or its perpendicular partner half the time)
        const isRow = pickRow >= 0;
        const idx = isRow ? pickRow : pickCol;
        const L = isRow ? w : h;
        for (let t = 0; t < L; t++) {
          const x = isRow ? t : idx, y = isRow ? idx : t;
          const v = this.g[y * w + x];
          const a1 = isRow ? this.colW[x] * (v === 1 ? 0 : this.colC1[x][y] - 1 - this.colDist[x])
                           : this.rowW[y] * (v === 1 ? 0 : this.rowC1[y][x] - 1 - this.rowDist[y]);
          const a0 = isRow ? this.colW[x] * (v === 0 ? 0 : this.colC0[x][y] - 1 - this.colDist[x])
                           : this.rowW[y] * (v === 0 ? 0 : this.rowC0[y][x] - 1 - this.rowDist[y]);
          wl[t] = a1 - a0;
        }
        let bestP = null, bestD = Infinity;
        const tries = 4;
        for (let s = 0; s < tries; s++) {
          this.placeLine(isRow ? rows[idx] : cols[idx], wl.subarray(0, L), s === 0 ? 0 : T, rng, P);
          const d = isRow ? this.rowMoveDelta(idx, P) : this.colMoveDelta(idx, P);
          if (d < bestD) { bestD = d; bestP = P.slice(); }
        }
        if (bestD <= 0 || rng() < Math.exp(-bestD / Math.max(T, 0.05))) {
          if (isRow) this.applyRowMove(idx, bestP, work); else this.applyColMove(idx, bestP, work);
        }
      } else {
        // focused flip move
        let bestCell = -1, bestD = Infinity;
        const noise = rng() < 0.08;
        const n = pickRow >= 0 ? w : h;
        const start = (rng() * n) | 0;
        for (let t = 0; t < n; t++) {
          const i = (start + t) % n;
          const x = pickRow >= 0 ? i : pickCol, y = pickRow >= 0 ? pickRow : i;
          const cell = y * w + x;
          const d = this.delta(x, y);
          const isTabu = step - this.tabu[cell] < tabuTenure;
          if (isTabu && this.total + d >= best) continue;
          if (d < bestD) { bestD = d; bestCell = cell; }
        }
        if (bestCell < 0 || noise) {
          const i = (rng() * n) | 0;
          bestCell = pickRow >= 0 ? pickRow * w + i : i * w + pickCol;
        }
        const bx = bestCell % w, by = (bestCell / w) | 0;
        this.g[bestCell] ^= 1;
        this.tabu[bestCell] = step;
        this.refreshRow(by, work);
        this.refreshCol(bx, work);
      }
      if (this.total < best) { best = this.total; bestG = this.g.slice(); sinceImprove = 0; }
      else sinceImprove++;
      if (this.onStep && step % 2000 === 0) this.onStep(step, best, this.total, work.cost);
      if (sinceImprove > 1200) {
        for (let y = 0; y < h; y++) if (this.rowDist[y] > 0) this.rowW[y] = Math.min(40, this.rowW[y] + 1);
        for (let x = 0; x < w; x++) if (this.colDist[x] > 0) this.colW[x] = Math.min(40, this.colW[x] + 1);
        sinceImprove = 0;
      }
      if (step % 4000 === 3999) {
        for (let y = 0; y < h; y++) this.rowW[y] = Math.max(1, this.rowW[y] * 0.85);
        for (let x = 0; x < w; x++) this.colW[x] = Math.max(1, this.colW[x] * 0.85);
      }
      this.lastBest = best; this.lastStep = step;
    }
    this.g.set(bestG);
    const g8 = new Int8Array(w * h);
    for (let i = 0; i < w * h; i++) g8[i] = this.g[i] === 1 ? F : E;
    return verifyGrid(this.p, g8) ? g8 : null;
  }
}


// ---------- driver ----------
function solvePuzzle(p, budget, rng, startAtt = 0) {
  const work = { cost: 0, limit: budget };
  const cells = p.w * p.h;
  const S = new Solver(p);
  const st = S.propagate(work, S.allSeeds());
  if (st === 'solved') return { g: S.g.slice(), solved: true, cost: work.cost, method: 'propagate' };
  if (st !== 'contradiction') {
    const attempts = [
      { nodes: 60000, cap: 220_000_000, opts: { refreshEvery: 16, refreshRounds: 3, noise: 0, damping: 0.4, consensus: 4, consensusRounds: 24, probeEvery: 200 } },
      { nodes: 120000, cap: 550_000_000, opts: { refreshEvery: 16, refreshRounds: 3, noise: 0, damping: 0.4, bpRounds0: 24, probeEvery: 4, probeCells: 120 } },
      { nodes: 80000, cap: 300_000_000, opts: { refreshEvery: 8, refreshRounds: 2, noise: 0, damping: 0.45, bpRounds0: 30, probeEvery: 20 } },
      { nodes: 160000, cap: 600_000_000, opts: { refreshEvery: 12, refreshRounds: 3, noise: 0.2, damping: 0.35, consensus: 6, consensusRounds: 30, probeEvery: 8, probeCells: 120 } },
      { nodes: 240000, cap: 800_000_000, opts: { refreshEvery: 24, refreshRounds: 4, noise: 0.3, damping: 0.5, bpRounds0: 24, trialValue: true, probeEvery: 2, probeCells: 100 } },
      { nodes: 400000, cap: 1_200_000_000, opts: { refreshEvery: 6, refreshRounds: 2, noise: 0.6, msgNoise: 4, damping: 0.35, consensus: 10, consensusRounds: 44, probeEvery: 4, probeCells: 140 } },
    ];
    for (let ai = 0; ai < attempts.length; ai++) {
      const att = attempts[(startAtt + ai) % attempts.length];
      if (work.cost > work.limit) break;
      const mark = S.trailLen;
      const savedLimit = work.limit;
      work.limit = Math.min(savedLimit, work.cost + att.cap);
      const g = S.solveBP(work, rng, att.nodes, att.opts);
      work.limit = savedLimit;
      if (g && verifyGrid(p, g)) return { g, solved: true, cost: work.cost, method: 'bp' };
      S.undoTo(mark);
    }
  }
  if (work.cost <= work.limit) {
    const mark = S.trailLen;
    const g = S.bpDfs(work, rng, 4000);
    if (g && verifyGrid(p, g)) return { g, solved: true, cost: work.cost, method: 'bpdfs' };
    S.undoTo(mark);
  }
  if (work.cost <= work.limit) {
    const g = S.solveProbe(work, rng, 200000);
    if (g && verifyGrid(p, g)) return { g, solved: true, cost: work.cost, method: 'probe' };
  }
  const S2 = new Solver(p);
  S2.propagate(work, S2.allSeeds());
  S2.ensureStats(work);
  const g = S2.g.slice();
  for (let i = 0; i < cells; i++) if (g[i] === U) {
    const y = (i / p.w) | 0, x = i % p.w;
    const pr = S2.rowProb[y][x], pc = S2.colProb[x][y];
    const m = (pr * pc) / (pr * pc + (1 - pr) * (1 - pc) + 1e-12);
    g[i] = m >= 0.5 ? F : E;
  }
  return { g, solved: verifyGrid(p, g), cost: work.cost, method: 'fallback' };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL = Number(process.env.NONO_BUDGET ?? 2_000_000_000);
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
puzzles.sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
let spent = 0;
const results = new Map();
for (const { id, p } of puzzles) {
  const cells = p.w * p.h;
  const share = cells <= 900 ? 0.01 : cells <= 2600 ? 0.05 : 0.11;
  const budget = Math.max(4_000_000, Math.min(TOTAL * share, TOTAL - spent));
  const r = solvePuzzle(p, budget, rngFrom(hashPuzzle(p)));
  spent += r.cost;
  results.set(id, r);
}
for (let round = 0; round < 3; round++) {
  const fails = puzzles.filter(({ id }) => !results.get(id).solved);
  if (!fails.length || spent >= TOTAL) break;
  for (const { id, p } of fails) {
    if (spent >= TOTAL) break;
    const budget = TOTAL - spent;
    let r2;
    if (round === 0) r2 = solvePuzzle(p, budget, rngFrom(hashPuzzle(p)), 1);
    else if (round === 1) {
      const S3 = new Solver(p);
      const work3 = { cost: 0, limit: budget };
      S3.propagate(work3, S3.allSeeds());
      r2 = { solved: false, cost: work3.cost };
      if (work3.cost <= work3.limit) {
        const g = S3.bpDfs(work3, rngFrom(hashPuzzle(p) ^ 0x51ab), 12000);
        r2 = { g, solved: !!(g && verifyGrid(p, g)), cost: work3.cost, method: 'bpdfs' };
      }
    } else r2 = solvePuzzle(p, budget, rngFrom(hashPuzzle(p) ^ 0x9e3779b9), 3);
    spent += r2.cost;
    if (r2.solved) results.set(id, r2);
  }
}
for (const { id, p } of puzzles) {
  const { g } = results.get(id);
  const rows = [];
  for (let y = 0; y < p.h; y++) { let s = ''; for (let x = 0; x < p.w; x++) s += g[y * p.w + x] === F ? '#' : '.'; rows.push(s); }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
