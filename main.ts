import { readFileSync, readdirSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0, F = 1, E = 2;
function parse(t) {
  const ls = t.trim().split('\n').map(s => s.trim().split(/\s+/).map(Number));
  const [w, h] = ls[0];
  return { w, h, rows: ls.slice(1, 1 + h), cols: ls.slice(1 + h, 1 + h + w) };
}
function hashP(p) {
  let x = 2166136261 >>> 0;
  const mix = (n) => { x ^= n + 1; x = Math.imul(x, 16777619) >>> 0; };
  mix(p.w); mix(p.h);
  for (const c of p.rows) { for (const n of c) mix(n); mix(97); }
  for (const c of p.cols) { for (const n of c) mix(n); mix(131); }
  return x >>> 0;
}
function rngFrom(seed) {
  let a = seed >>> 0;
  return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
// line DP scratch (max L=70, maxK=35)
const W = 128, KK = 40;
const pre = new Uint8Array(KK * W), suf = new Uint8Array(KK * W), ePre = new Int32Array(W), canF = new Uint8Array(W), canE = new Uint8Array(W), diffA = new Int32Array(W);
// returns 0 ok, -1 contradiction; fills canF/canE for unknown cells
function lineFast(line, clue, L, work) {
  work.cost += L * (clue.length + 1) * 2;
  const k = clue.length;
  if (k === 1 && clue[0] === 0) {
    for (let t = 0; t < L; t++) { canF[t] = 0; canE[t] = 1; if (line[t] === F) return -1; }
    return 0;
  }
  ePre[0] = 0;
  for (let t = 0; t < L; t++) ePre[t + 1] = ePre[t] + (line[t] === E ? 1 : 0);
  for (let j = 0; j <= k; j++) for (let s = 0; s <= L; s++) { pre[j * W + s] = 0; suf[j * W + s] = 0; }
  pre[0] = 1;
  for (let s = 0; s <= L; s++) if (pre[s] && s < L && line[s] !== F) pre[s + 1] = 1;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (ePre[s + len] - ePre[s] !== 0) continue;
      const ok = j === 0 ? pre[s] === 1 : (s >= 1 && line[s - 1] !== F && pre[j * W + s - 1] === 1);
      if (ok) pre[(j + 1) * W + s + len] = 1;
    }
    for (let s = 0; s <= L; s++) if (pre[(j + 1) * W + s] && s < L && line[s] !== F) pre[(j + 1) * W + s + 1] = 1;
  }
  if (!pre[k * W + L]) return -1;
  suf[k * W + L] = 1;
  for (let s = L; s >= 0; s--) if (suf[k * W + s] && s > 0 && line[s - 1] !== F) suf[k * W + s - 1] = 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      if (ePre[e] - ePre[s] !== 0) continue;
      const ok = j === k - 1 ? suf[k * W + e] === 1 : (e < L && line[e] !== F && suf[(j + 1) * W + e + 1] === 1);
      if (ok) suf[j * W + s] = 1;
    }
    for (let s = L; s >= 0; s--) if (suf[j * W + s] && s > 0 && line[s - 1] !== F) suf[j * W + s - 1] = 1;
  }
  diffA.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      if (ePre[e] - ePre[s] !== 0) continue;
      const lo = j === 0 ? pre[s] === 1 : (s >= 1 && line[s - 1] !== F && pre[j * W + s - 1] === 1);
      if (!lo) continue;
      const ro = j === k - 1 ? suf[k * W + e] === 1 : (e < L && line[e] !== F && suf[(j + 1) * W + e + 1] === 1);
      if (!ro) continue;
      diffA[s]++; diffA[e]--;
    }
  }
  let acc = 0;
  for (let t = 0; t < L; t++) {
    acc += diffA[t]; canF[t] = acc > 0 ? 1 : 0;
    canE[t] = 0;
    if (line[t] !== F) for (let j = 0; j <= k; j++) if (pre[j * W + t] && suf[j * W + t + 1]) { canE[t] = 1; break; }
  }
  return 0;
}
function cluesOf(arr) {
  const r = []; let c = 0;
  for (const v of arr) { if (v === F) c++; else { if (c) r.push(c); c = 0; } }
  if (c) r.push(c);
  return r.length ? r : [0];
}
function verify(p, g) {
  for (let y = 0; y < p.h; y++) {
    const row = []; for (let x = 0; x < p.w; x++) row.push(g[y * p.w + x]);
    const c = cluesOf(row), cl = p.rows[y];
    if (c.length !== cl.length || c.some((v, i) => v !== cl[i])) return false;
  }
  for (let x = 0; x < p.w; x++) {
    const col = []; for (let y = 0; y < p.h; y++) col.push(g[y * p.w + x]);
    const c = cluesOf(col), cl = p.cols[x];
    if (c.length !== cl.length || c.some((v, i) => v !== cl[i])) return false;
  }
  return true;
}
class S {
  constructor(p) {
    this.p = p;
    const N = p.w * p.h;
    this.g = new Uint8Array(N);
    this.trail = new Int32Array(N);
    this.trailLen = 0;
    this.unknowns = N;
    this.lb = new Uint8Array(128);
    this.q = new Int32Array(p.w + p.h);
    this.inq = new Uint8Array(p.w + p.h);
    this.activity = new Float64Array(N);
    this.depthOf = new Int32Array(N).fill(-1);
    this.reasonLine = new Int32Array(N).fill(-2);
    this.trailPos = new Int32Array(N).fill(-1);
    this.curDepth = 0;
    this.conflictLine = -1;
    this.conflictNogood = -1;
    this.nogoods = [];
    this.ngWatch = new Map();
    this.rowMsg = new Float64Array(N);
    this.colMsg = new Float64Array(N);
    this.bpLine = new Uint8Array(128);
    this.bpWt = new Float64Array(128);
    this.bpMarg = new Float64Array(128);
    this.bpF = new Float64Array(KK * 128);
    this.bpB = new Float64Array(KK * 128);
    this.bpWp = new Float64Array(128);
    this.bpE = new Int32Array(128);
    this.bpM = new Float64Array(128);
    this.minUnk = N;
    this.dirtyR = new Uint8Array(p.h);
    this.dirtyC = new Uint8Array(p.w);
    this.bpQ = new Int32Array(p.w + p.h);
    this.bpInQ = new Uint8Array(p.w + p.h);
    this.bpAllDirty = true;
    this.probedAt = new Int32Array(N).fill(-1);
    this.pCacheDepth = new Int32Array(N * 2).fill(-1);
    this.pCacheSig = new Int32Array(N * 2);
    this.pathSigs = [0];
    this.gainF = new Int32Array(N);
    this.gainE = new Int32Array(N);
  }
  setCell(c, v) {
    this.g[c] = v;
    this.trailPos[c] = this.trailLen;
    this.trail[this.trailLen++] = c;
    this.unknowns--;
    this.depthOf[c] = this.curDepth;
    this.dirtyR[(c / this.p.w) | 0] = 1;
    this.dirtyC[c % this.p.w] = 1;
  }
  undoTo(mark) {
    while (this.trailLen > mark) { const c = this.trail[--this.trailLen]; this.g[c] = U; this.unknowns++; this.depthOf[c] = -1; }
  }
  allSeeds() { const a = []; for (let i = 0; i < this.p.w + this.p.h; i++) a.push(i); return a; }
  propagate(work, seeds) {
    const { w, h, rows, cols } = this.p;
    const q = this.q, inq = this.inq, cap = q.length;
    let qh = 0, qt = 0, qn = 0;
    const push = (li) => { if (!inq[li]) { inq[li] = 1; q[qt] = li; qt = (qt + 1) % cap; qn++; } };
    for (const s of seeds) push(s);
    while (qn > 0) {
      const li = q[qh]; qh = (qh + 1) % cap; qn--; inq[li] = 0;
      const isRow = li < h, idx = isRow ? li : li - h, L = isRow ? w : h;
      for (let t = 0; t < L; t++) this.lb[t] = isRow ? this.g[idx * w + t] : this.g[t * w + idx];
      // completed line: validate
      let complete = true;
      for (let t = 0; t < L; t++) if (this.lb[t] === U) { complete = false; break; }
      if (complete) {
        const c = cluesOf(this.lb.subarray(0, L)), cl = isRow ? rows[idx] : cols[idx];
        if (c.length !== cl.length || c.some((v, i) => v !== cl[i])) { this.conflictLine = li; while (qn > 0) { inq[q[qh]] = 0; qh = (qh + 1) % cap; qn--; } return 'contradiction'; }
        continue;
      }
      if (lineFast(this.lb.subarray(0, L), isRow ? rows[idx] : cols[idx], L, work) < 0) {
        this.conflictLine = li;
        while (qn > 0) { inq[q[qh]] = 0; qh = (qh + 1) % cap; qn--; }
        return 'contradiction';
      }
      for (let t = 0; t < L; t++) {
        if (this.lb[t] !== U) continue;
        const cell = isRow ? idx * w + t : t * w + idx;
        if (!canF[t] && !canE[t]) { this.conflictLine = li; while (qn > 0) { inq[q[qh]] = 0; qh = (qh + 1) % cap; qn--; } return 'contradiction'; }
        if (!canF[t] || !canE[t]) {
          this.setCell(cell, canF[t] ? F : E);
          this.reasonLine[cell] = li;
          push(isRow ? h + t : t);
          if (this.ngPropagate(cell, work) === 'contradiction') { while (qn > 0) { inq[q[qh]] = 0; qh = (qh + 1) % cap; qn--; } return 'contradiction'; }
        }
      }
      if (work.cost > work.limit) { while (qn > 0) { inq[q[qh]] = 0; qh = (qh + 1) % cap; qn--; } return 'stuck'; }
    }
    return this.unknowns === 0 ? 'solved' : 'stuck';
  }
  ngPropagate(cell, work) {
    const ids = this.ngWatch.get(cell);
    if (!ids) return 'ok';
    const { w, h } = this.p;
    for (const id of ids) {
      const ng = this.nogoods[id];
      if (!ng) continue;
      let unass = 0, lastCell = -1, lastVal = 0, sat = false;
      for (const lit of ng.lits) {
        const c = lit >> 1, v = (lit & 1) ? F : E;
        if (this.g[c] === U) { unass++; lastCell = c; lastVal = v; }
        else if (this.g[c] !== v) { sat = true; break; }
      }
      if (sat) continue;
      if (unass === 0) { this.conflictNogood = id; this.conflictLine = -1; return 'contradiction'; }
      if (unass === 1) {
        this.setCell(lastCell, lastVal === F ? E : F);
        this.reasonLine[lastCell] = -3 - id;
        const st = this.propagate(work, [(lastCell / w) | 0, h + (lastCell % w)]);
        if (st === 'contradiction') return 'contradiction';
      }
    }
    return 'ok';
  }
  addNogood(lits) {
    if (!lits.length || lits.length > 80) return;
    const id = this.nogoods.length;
    this.nogoods.push({ lits: Int32Array.from(lits) });
    for (const lit of lits) {
      const c = lit >> 1;
      let a = this.ngWatch.get(c);
      if (!a) { a = []; this.ngWatch.set(c, a); }
      a.push(id);
    }
  }
  trial(cell, val, work) {
    const { w, h } = this.p;
    const mark = this.trailLen;
    const saveCL = this.conflictLine, saveCN = this.conflictNogood;
    this.setCell(cell, val);
    const st = this.propagate(work, [(cell / w) | 0, h + (cell % w)]);
    const settled = [];
    for (let i = mark + 1; i < this.trailLen; i++) settled.push([this.trail[i], this.g[this.trail[i]]]);
    this.undoTo(mark);
    this.conflictLine = saveCL; this.conflictNogood = saveCN;
    return { status: st, settled };
  }
  lineCells(id) {
    const { w, h } = this.p;
    const out = [];
    if (id < h) for (let x = 0; x < w; x++) out.push(id * w + x);
    else for (let y = 0; y < h; y++) out.push(y * w + (id - h));
    return out;
  }
  lineTotal(line, clue, L, work) {
    work.cost += L * (clue.length + 1) * 3;
    const k = clue.length;
    if (k === 1 && clue[0] === 0) { for (let t = 0; t < L; t++) if (line[t] === F) return -Infinity; return 0; }
    const fwd = new Float64Array(KK * W);
    const ePreL = new Int32Array(W);
    const lse = (a, b) => { if (a === -Infinity) return b; if (b === -Infinity) return a; const m = Math.max(a, b); return m + Math.log1p(Math.exp(-Math.abs(a - b))); };
    ePreL[0] = 0;
    for (let t = 0; t < L; t++) ePreL[t + 1] = ePreL[t] + (line[t] === E ? 1 : 0);
    fwd.fill(-Infinity, 0, (k + 1) * W);
    fwd[0] = 0;
    for (let s = 0; s < L; s++) if (fwd[s] !== -Infinity && line[s] !== F) fwd[s + 1] = lse(fwd[s + 1], fwd[s]);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (ePreL[s + len] - ePreL[s] !== 0) continue;
        const left = j === 0 ? fwd[s] : (s >= 1 && line[s - 1] !== F ? fwd[j * W + s - 1] : -Infinity);
        if (left === -Infinity) continue;
        fwd[(j + 1) * W + s + len] = lse(fwd[(j + 1) * W + s + len], left);
      }
      for (let s = 0; s < L; s++) if (fwd[(j + 1) * W + s] !== -Infinity && line[s] !== F) fwd[(j + 1) * W + s + 1] = lse(fwd[(j + 1) * W + s + 1], fwd[(j + 1) * W + s]);
    }
    return fwd[k * W + L];
  }
  probePass(work, rng, maxProbes) {
    const { w, h, rows, cols } = this.p;
    const lineOrder = [];
    for (let y = 0; y < h; y++) {
      let unk = 0;
      for (let x = 0; x < w; x++) { this.lb[x] = this.g[y * w + x]; if (this.lb[x] === U) unk++; }
      if (unk) lineOrder.push([this.lineTotal(this.lb.subarray(0, w), rows[y], w, work), y]);
    }
    for (let x = 0; x < w; x++) {
      let unk = 0;
      for (let y = 0; y < h; y++) { this.lb[y] = this.g[y * w + x]; if (this.lb[y] === U) unk++; }
      if (unk) lineOrder.push([this.lineTotal(this.lb.subarray(0, h), cols[x], h, work), h + x]);
    }
    lineOrder.sort((a, b) => a[0] - b[0]);
    const cand = [], seenC = new Set();
    for (const [, id] of lineOrder) {
      if (cand.length >= maxProbes * 2) break;
      const isRow = id < h, idx = isRow ? id : id - h, L = isRow ? w : h;
      for (let t = 0; t < L; t++) {
        const cell = isRow ? idx * w + t : t * w + idx;
        if (this.g[cell] === U && !seenC.has(cell)) { seenC.add(cell); cand.push(cell); }
      }
    }
    // order by count-marginal entropy
    const wt0 = new Float64Array(128);
    const marg = new Float64Array(128);
    const score = new Map();
    for (const cell of cand) score.set(cell, 0);
    const rowP = new Map(), colP = new Map();
    for (let y = 0; y < h; y++) {
      let need = false;
      for (let x = 0; x < w; x++) { this.lb[x] = this.g[y * w + x]; if (score.has(y * w + x)) need = true; }
      if (!need) continue;
      this.lineMarginals(this.lb.subarray(0, w), rows[y], wt0.subarray(0, w), marg, work);
      for (let x = 0; x < w; x++) rowP.set(y * w + x, marg[x]);
    }
    for (let x = 0; x < w; x++) {
      let need = false;
      for (let y = 0; y < h; y++) { this.lb[y] = this.g[y * w + x]; if (score.has(y * w + x)) need = true; }
      if (!need) continue;
      this.lineMarginals(this.lb.subarray(0, h), cols[x], wt0.subarray(0, h), marg, work);
      for (let y = 0; y < h; y++) colP.set(y * w + x, marg[y]);
    }
    for (const cell of cand) {
      const pr = rowP.get(cell) ?? 0.5, pc = colP.get(cell) ?? 0.5;
      const m = (pr * pc) / (pr * pc + (1 - pr) * (1 - pc) + 1e-12);
      score.set(cell, Math.abs(m - 0.5) - Math.min(0.3, this.activity[cell] * 0.01));
    }
    cand.sort((a, b) => score.get(a) - score.get(b));
    let probes = 0, progress = true;
    while (progress && probes < maxProbes) {
      progress = false;
      for (const cell of cand) {
        if (probes >= maxProbes || work.cost > work.limit) break;
        if (this.g[cell] !== U) continue;
        if (this.probedAt[cell] === this.trailLen) continue;
        this.probedAt[cell] = this.trailLen;
        probes++;
        const x = cell % w, y = (cell / w) | 0;
        const depth = this.pathSigs.length - 1;
        let contraF = this.pCacheDepth[cell * 2 + 1] >= 0 && this.pCacheDepth[cell * 2 + 1] <= depth && this.pathSigs[this.pCacheDepth[cell * 2 + 1]] === this.pCacheSig[cell * 2 + 1];
        let contraE = this.pCacheDepth[cell * 2] >= 0 && this.pCacheDepth[cell * 2] <= depth && this.pathSigs[this.pCacheDepth[cell * 2]] === this.pCacheSig[cell * 2];
        let tF = null, tE = null;
        if (!contraF) { tF = this.trial(cell, F, work); if (tF.status === 'contradiction') { contraF = true; this.pCacheDepth[cell * 2 + 1] = depth; this.pCacheSig[cell * 2 + 1] = this.pathSigs[depth]; } }
        if (!contraE) { tE = this.trial(cell, E, work); if (tE.status === 'contradiction') { contraE = true; this.pCacheDepth[cell * 2] = depth; this.pCacheSig[cell * 2] = this.pathSigs[depth]; } }
        if (contraF && contraE) return 'contradiction';
        if (contraF || contraE) {
          this.setCell(cell, contraF ? E : F); this.reasonLine[cell] = -1;
          const st = this.propagate(work, [y, h + x]);
          if (st === 'contradiction') return 'contradiction';
          progress = true;
          continue;
        }
        if (tF) this.gainF[cell] = tF.settled.length;
        if (tE) this.gainE[cell] = tE.settled.length;
        if (!tF || !tE) continue;
        const mapE = new Map(tE.settled);
        let fixed = 0;
        const seeds = [];
        for (const [c2, v2] of tF.settled) {
          if (mapE.get(c2) === v2 && this.g[c2] === U) {
            this.setCell(c2, v2); this.reasonLine[c2] = -1;
            seeds.push((c2 / w) | 0, h + (c2 % w));
            fixed++;
          }
        }
        if (fixed) {
          const st = this.propagate(work, seeds);
          if (st === 'contradiction') return 'contradiction';
          progress = true;
        }
      }
    }
    return 'ok';
  }
  lineMarginals(line, clue, wt, out, work) {
    const L = line.length, k = clue.length, Wd = L + 1;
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
      const len = clue[j - 1], jW = j * Wd, pW = (j - 1) * Wd;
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
    const logZ = fwd[k * Wd + L];
    if (logZ === NEG) return false;
    for (let i = 0; i <= L; i++) {
      let ok = true;
      for (let t = i; t < L; t++) if (line[t] === F) { ok = false; break; }
      bwd[k * Wd + i] = ok ? 0 : NEG;
    }
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j], jW = j * Wd, nW = (j + 1) * Wd;
      bwd[jW + L] = NEG;
      for (let i = L - 1; i >= 0; i--) {
        let v = line[i] !== F ? bwd[jW + i + 1] : NEG;
        const e = i + len;
        if (e <= L && ePre[e] - ePre[i] === 0) {
          const aft = j === k - 1 ? bwd[k * Wd + e] : (e < L && line[e] !== F ? bwd[nW + e + 1] : NEG);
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
        const before = j === 0 ? fwd[s] : (s >= 1 && line[s - 1] !== F ? fwd[j * Wd + s - 1] : NEG);
        const after = j === k - 1 ? bwd[k * Wd + e] : (e < L && line[e] !== F ? bwd[(j + 1) * Wd + e + 1] : NEG);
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
      for (let y = 0; y < h; y++) if (this.dirtyR[y]) push(y);
      for (let x = 0; x < w; x++) if (this.dirtyC[x]) push(h + x);
    }
    this.dirtyR.fill(0); this.dirtyC.fill(0);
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
  solveBP(work, rng, nodeLimit, opts) {
    const { w, h } = this.p;
    const damping = opts.damping ?? 0.4;
    const refreshEvery = opts.refreshEvery ?? 200;
    const noise = opts.noise ?? 0;
    this.rowMsg.fill(0); this.colMsg.fill(0);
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
    } else if (!this.bpRounds(opts.bpRounds0 ?? 30, damping, work)) return null;
    const belief = (c) => this.rowMsg[c] + this.colMsg[c];
    let order = [], oi = 0;
    const rebuildOrder = () => {
      order = [];
      for (let c = 0; c < w * h; c++) if (this.g[c] === U) order.push(c);
      order.sort((a, b) => (Math.abs(belief(b)) + Math.min(4, this.activity[b] * 0.1) + rng() * noise) - (Math.abs(belief(a)) + Math.min(4, this.activity[a] * 0.1) + rng() * noise));
      oi = 0;
    };
    rebuildOrder();
    const stack = [];
    let nodes = 0, sinceRefresh = 0;
    const conflictDepths = () => {
      const depths = new Set();
      const seen = new Set();
      const queue = [];
      const addCell = (c) => { if (!seen.has(c)) { seen.add(c); queue.push(c); } };
      if (this.conflictNogood >= 0) {
        const ng = this.nogoods[this.conflictNogood];
        if (ng) for (const lit of ng.lits) addCell(lit >> 1);
      } else if (this.conflictLine >= 0) {
        for (const c of this.lineCells(this.conflictLine)) if (this.g[c] !== U) addCell(c);
      }
      while (queue.length) {
        const c = queue.pop();
        const d = this.depthOf[c];
        if (d <= 0) continue;
        if (d < stack.length) depths.add(d);
        const r = this.reasonLine[c];
        if (r >= 0) { for (const c2 of this.lineCells(r)) if (this.g[c2] !== U && this.trailPos[c2] < this.trailPos[c]) addCell(c2); }
        else if (r <= -3) { const ng = this.nogoods[-3 - r]; if (ng) for (const lit of ng.lits) addCell(lit >> 1); }
      }
      return depths;
    };
    const recordNogood = (fr) => {
      const lits = [];
      const dset = new Set([...fr.cset, stack.length]);
      for (const d of dset) {
        if (d >= 1 && d <= stack.length) {
          const f2 = stack[d - 1];
          const v = f2.side === 0 ? f2.val : (f2.val === F ? E : F);
          lits.push(f2.cell * 2 + (v === F ? 1 : 0));
        }
      }
      if (lits.length >= 2) this.addNogood(lits);
    };
    const doCBJ = () => {
      let cset = conflictDepths();
      while (stack.length) {
        const fr = stack[stack.length - 1];
        for (const d of cset) if (d < stack.length) fr.cset.add(d);
        if (fr.side === 0) {
          fr.side = 1; nodes++; sinceRefresh++;
          this.undoTo(fr.mark);
          this.curDepth = stack.length;
          const v2 = fr.val === F ? E : F;
          this.pathSigs[stack.length] = (Math.imul(this.pathSigs[stack.length - 1], 31) + fr.cell * 2 + (v2 === F ? 1 : 0) + 1) | 0;
          this.activity[fr.cell] += 1;
          this.setCell(fr.cell, v2); this.reasonLine[fr.cell] = -1;
          const st = this.propagate(work, [(fr.cell / w) | 0, h + (fr.cell % w)]);
          if (st === 'solved') return 'solved';
          if (st === 'stuck') return 'stuck';
          cset = conflictDepths();
          continue;
        }
        recordNogood(fr);
        if (!fr.cset.size) { stack.pop(); this.undoTo(fr.mark); this.pathSigs.length = stack.length + 1; cset = new Set(); continue; }
        const target = Math.max(...fr.cset);
        const merged = new Set(fr.cset);
        while (stack.length > target) { const pf = stack.pop(); this.undoTo(pf.mark); this.activity[pf.cell] += 1; for (const d of pf.cset) merged.add(d); }
        this.pathSigs.length = stack.length + 1;
        if (!stack.length) break;
        cset = merged;
      }
      return 'fail';
    };
    while (nodes <= nodeLimit && work.cost <= work.limit) {
      if (this.unknowns === 0) return this.g.slice();
      if (this.unknowns < this.minUnk) this.minUnk = this.unknowns;
      if (nodes > 0 && nodes % (this.unknowns < 400 ? 1 : (opts.probeEvery ?? 800)) === 0) {
        this.curDepth = stack.length;
        const pr = this.probePass(work, rng, opts.probeCells ?? 120);
        if (this.unknowns === 0) return this.g.slice();
        if (pr === 'contradiction') {
          const r = doCBJ();
          if (r === 'solved') return this.g.slice();
          if (r === 'fail') return null;
          continue;
        }
      }
      while (oi < order.length && this.g[order[oi]] !== U) oi++;
      if (oi >= order.length) {
        if (this.unknowns === 0) return this.g.slice();
        this.bpQueue(work, 3 * (w + h), 0.5);
        rebuildOrder();
        if (!order.length) return this.unknowns === 0 ? this.g.slice() : null;
      }
      if (sinceRefresh >= refreshEvery) {
        this.bpQueue(work, (opts.refreshRounds ?? 3) * (w + h), 0.5);
        rebuildOrder();
        sinceRefresh = 0;
        continue;
      }
      let cell = order[oi];
      if (this.unknowns < 150) {
        let bestG = -1;
        for (let c = 0; c < w * h; c++) {
          if (this.g[c] !== U) continue;
          const gv = Math.min(this.gainF[c], this.gainE[c]);
          if (gv > bestG) { bestG = gv; cell = c; }
        }
      }
      let val = belief(cell) >= 0 ? F : E;
      if (this.unknowns < 150) val = this.gainF[cell] >= this.gainE[cell] ? F : E;
      let presetSide = 0;
      if (opts.trialValue) {
        const tF = this.trial(cell, F, work);
        const tE = this.trial(cell, E, work);
        if (tF.status === 'contradiction' && tE.status === 'contradiction') {
          this.conflictLine = -1; this.conflictNogood = -1;
          stack.push({ cell, side: 1, mark: this.trailLen, val: F, cset: new Set() });
          this.pathSigs[stack.length] = (Math.imul(this.pathSigs[stack.length - 1], 31) + cell * 2 + 0 + 1) | 0;
          this.curDepth = stack.length;
          this.setCell(cell, E); this.reasonLine[cell] = -1;
          nodes++; sinceRefresh++;
          const st = this.propagate(work, [(cell / w) | 0, h + (cell % w)]);
          if (st === 'solved') return this.g.slice();
          if (st === 'stuck') continue;
          const r = doCBJ();
          if (r === 'solved') return this.g.slice();
          if (r === 'fail') return null;
          continue;
        }
        if (tF.status === 'contradiction') { val = E; presetSide = 1; }
        else if (tE.status === 'contradiction') { val = F; presetSide = 1; }
        else val = tF.settled.length >= tE.settled.length ? F : E;
      }
      const mark = this.trailLen;
      stack.push({ cell, side: presetSide, mark, val: presetSide ? (val === F ? E : F) : val, cset: new Set() });
      this.pathSigs[stack.length] = (Math.imul(this.pathSigs[stack.length - 1], 31) + cell * 2 + (val === F ? 1 : 0) + 1) | 0;
      this.curDepth = stack.length;
      this.setCell(cell, val); this.reasonLine[cell] = -1;
      nodes++; sinceRefresh++;
      const st = this.propagate(work, [(cell / w) | 0, h + (cell % w)]);
      if (st === 'solved') return this.g.slice();
      if (st === 'contradiction') {
        const r = doCBJ();
        if (r === 'solved') return this.g.slice();
        if (r === 'fail') return null;
        if (nodes % 40 === 0) { this.bpQueue(work, 2 * (w + h), 0.5); rebuildOrder(); sinceRefresh = 0; }
      }
    }
    return null;
  }
}
function solvePuzzle(p, budget, rng, order = null) {
  const work = { cost: 0, limit: budget };
  const cells = p.w * p.h;
  const S0 = new S(p);
  const st = S0.propagate(work, S0.allSeeds());
  if (st === 'solved') return { g: S0.g.slice(), solved: true, cost: work.cost };
  if (st !== 'contradiction') {
    const attempts = [
      { nodes: 90000, cap: 650_000_000, opts: { refreshEvery: 16, refreshRounds: 3, noise: 0, damping: 0.4, consensus: 4, consensusRounds: 24, probeEvery: 200 } },
      { nodes: 120000, cap: 350_000_000, opts: { refreshEvery: 16, refreshRounds: 3, noise: 0, damping: 0.4, bpRounds0: 24, probeEvery: 4, probeCells: 120 } },
      { nodes: 120000, cap: 700_000_000, opts: { refreshEvery: 8, refreshRounds: 2, noise: 0.15, damping: 0.45, bpRounds0: 30, probeEvery: 4, probeCells: 140 } },
      { nodes: 160000, cap: 700_000_000, opts: { refreshEvery: 12, refreshRounds: 3, noise: 0, damping: 0.38, consensus: 3, consensusRounds: 20, probeEvery: 6, probeCells: 120 } },
      { nodes: 80000, cap: 300_000_000, opts: { refreshEvery: 8, refreshRounds: 2, noise: 0, damping: 0.45, bpRounds0: 30, probeEvery: 20 } },
      { nodes: 160000, cap: 600_000_000, opts: { refreshEvery: 12, refreshRounds: 3, noise: 0.2, damping: 0.35, consensus: 6, consensusRounds: 30, probeEvery: 8, probeCells: 120 } },
      { nodes: 240000, cap: 800_000_000, opts: { refreshEvery: 24, refreshRounds: 4, noise: 0.3, damping: 0.5, bpRounds0: 24, trialValue: true, probeEvery: 2, probeCells: 100 } },
      { nodes: 400000, cap: 1_200_000_000, opts: { refreshEvery: 6, refreshRounds: 2, noise: 0.6, msgNoise: 4, damping: 0.35, consensus: 10, consensusRounds: 44, probeEvery: 4, probeCells: 140 } },
    ];
    const ord = order ?? attempts.map((_, i) => i);
    for (let ai = 0; ai < ord.length; ai++) {
      const att = attempts[ord[ai]];
      if (work.cost > work.limit) break;
      const mark = S0.trailLen;
      const savedLimit = work.limit;
      work.limit = Math.min(savedLimit, work.cost + att.cap);
      const g = S0.solveBP(work, rng, att.nodes, att.opts);
      work.limit = savedLimit;
      if (g && verify(p, g)) return { g, solved: true, cost: work.cost };
      S0.undoTo(mark);
    }
  }
  S0.bpRounds(20, 0.45, work);
  const g = S0.g.slice();
  for (let i = 0; i < cells; i++) if (g[i] === U) g[i] = (S0.rowMsg[i] + S0.colMsg[i]) >= 0 ? F : E;
  return { g, solved: verify(p, g), cost: work.cost };
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL = Number(process.env.NONO_BUDGET ?? 2_200_000_000);
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
puzzles.sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
let spent = 0;
const results = new Map();
for (const { id, p } of puzzles) {
  const cells = p.w * p.h;
  const share = cells <= 900 ? 0.01 : cells <= 2600 ? 0.05 : 0.2;
  const budget = Math.max(4_000_000, Math.min(TOTAL * share, TOTAL - spent));
  const r = solvePuzzle(p, budget, rngFrom(hashP(p)));
  spent += r.cost;
  results.set(id, r);
}
for (let round = 0; round < 3; round++) {
  const fails = puzzles.filter(({ id }) => !results.get(id).solved).sort((a, b) => b.p.w * b.p.h - a.p.w * a.p.h);
  if (!fails.length || spent >= TOTAL) break;
  for (const { id, p } of fails) {
    if (spent >= TOTAL) break;
    const budget = TOTAL - spent;
    let r2;
    if (round === 0) r2 = solvePuzzle(p, budget, rngFrom(hashP(p)), [1, 0, 2, 3, 4, 5, 6, 7]);
    else if (round === 1) r2 = solvePuzzle(p, budget, rngFrom(hashP(p) ^ 0x51ab), [2, 4, 6, 1, 0, 3, 5, 7]);
    else r2 = solvePuzzle(p, budget, rngFrom(hashP(p) ^ 0x9e3779b9), [3, 4, 5, 6, 7, 0, 1, 2]);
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
