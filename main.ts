// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// One program answers 10 instances in a single run: it reads /input/<id>/puzzle.txt
// and writes /output/<id>/solution.txt ('#' filled, '.' empty, one line per row).
// Deterministic: every budget is a work count (line solves / probe trials), never
// the wall clock, so two executions write the same bytes.
//
// Method (all original code, no dependencies):
//   * Exact line solving by forward/backward DP over the clue blocks, which also
//     counts the consistent placements of a line (capped).
//   * Constraint propagation to a fixed point, with a trail so a search step can
//     be undone without copying the grid.
//   * Full probing: every unknown cell tried both ways; a value that contradicts
//     is ruled out, and cells both trials agree on are fixed.
//   * Depth-first search branching on whole lines: the line with the fewest
//     consistent placements is tried placement by placement (with probing of
//     the branch line's cells first), falling back to single-cell branching
//     when no line has a small exact placement count.
//   * A per-instance work budget (and a global cap) keeps the whole 10-instance
//     run well inside the 60-second wall on one CPU.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

class Solver {
  constructor(W, H, rows, cols) {
    this.W = W;
    this.H = H;
    this.rows = rows;
    this.cols = cols;
    this.N = W * H;
    this.grid = new Int8Array(this.N);
    this.trail = new Int32Array(this.N);
    this.trailLen = 0;
    this.queue = [];
    this.rowDirty = new Uint8Array(H);
    this.colDirty = new Uint8Array(W);
    const maxL = Math.max(W, H);
    // Safe upper bound on the number of blocks in any line of this length.
    const maxK = Math.ceil(maxL / 2) + 1;
    this.maxL = maxL;
    const SZ = (maxK + 1) * (maxL + 2);
    this.fwd = new Uint8Array(SZ);
    this.bwd = new Uint8Array(SZ);
    this.cnt = new Float64Array(SZ);
    this.emptyPref = new Int32Array(maxL + 1);
    this.filledPref = new Int32Array(maxL + 1);
    this.canEmpty = new Uint8Array(maxL);
    this.fillMark = new Int32Array(maxL + 1);
    this.line = new Int8Array(maxL);
    this.out = new Int8Array(maxL);
    this.mark = new Int8Array(this.N);
    this.stamp = new Int32Array(this.N);
    this.stampTok = 0;
    this.aList = new Int32Array(this.N);
    this.agreeIdx = new Int32Array(this.N);
    this.agreeVal = new Int8Array(this.N);
    this.work = 0; // line solves spent
    this.nodes = 0; // search nodes visited
    this.trials = 0; // probe trials spent
    this.budget = Infinity; // max line solves for this puzzle
    this.probeBudget = Infinity; // max probe trials for this puzzle
    this.probeDepth = 0; // full probing at search depth <= this
  }

  checkpoint() { return this.trailLen; }
  restore(cp) { while (this.trailLen > cp) this.grid[this.trail[--this.trailLen]] = UNKNOWN; }
  setCell(idx, v) { this.grid[idx] = v; this.trail[this.trailLen++] = idx; }

  dirtyCell(x, y) {
    if (!this.rowDirty[y]) { this.rowDirty[y] = 1; this.queue.push(y); }
    if (!this.colDirty[x]) { this.colDirty[x] = 1; this.queue.push(this.H + x); }
  }
  dirtyAll() {
    this.queue.length = 0;
    this.rowDirty.fill(1);
    this.colDirty.fill(1);
    for (let y = 0; y < this.H; y++) this.queue.push(y);
    for (let x = 0; x < this.W; x++) this.queue.push(this.H + x);
  }
  dirtyLine(isRow, idx) {
    this.queue.length = 0;
    this.rowDirty.fill(0);
    this.colDirty.fill(0);
    if (isRow) {
      this.rowDirty[idx] = 1;
      this.queue.push(idx);
      for (let x = 0; x < this.W; x++) { this.colDirty[x] = 1; this.queue.push(this.H + x); }
    } else {
      this.colDirty[idx] = 1;
      this.queue.push(this.H + idx);
      for (let y = 0; y < this.H; y++) { this.rowDirty[y] = 1; this.queue.push(y); }
    }
  }

  // Solve the line in this.line[0..L) against clue. Writes the cells every
  // consistent placement agrees on into this.out. Returns {ok, count} where
  // count is the number of consistent placements, capped at cap + 1.
  lineSolve(L, clue, cap) {
    this.work++;
    const k = clue.length;
    const line = this.line;
    const out = this.out;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const cnt = this.cnt;
    const emptyPref = this.emptyPref;
    const filledPref = this.filledPref;
    let e = 0;
    let f = 0;
    for (let i = 0; i < L; i++) {
      emptyPref[i] = e;
      filledPref[i] = f;
      if (line[i] === EMPTY) e++;
      else if (line[i] === FILLED) f++;
    }
    emptyPref[L] = e;
    filledPref[L] = f;
    const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
    const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
    const W1 = L + 1;
    const W2 = L + 2;
    // fwd[j][i]: the first j blocks fit in [0, i).
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = 0;
        if (fwd[base + i - 1] && line[i - 1] !== FILLED) ok = 1;
        else {
          const s = i - len;
          if (s >= 0 && noEmpty(s, i)) {
            if (j === 1) ok = fwd[s] ? 1 : 0;
            else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) ok = 1;
          }
        }
        fwd[base + i] = ok;
      }
    }
    if (!fwd[k * W1 + L]) return { ok: false, count: 0 };
    // bwd[j][i]: blocks j..k-1 fit in [i, L).
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = 0;
        if (line[i] !== FILLED && bwd[base + i + 1]) ok = 1;
        else {
          const en = i + len;
          if (en <= L && noEmpty(i, en)) {
            if (j === k - 1) ok = bwd[k * W2 + en] ? 1 : 0;
            else if (en < L && line[en] !== FILLED && bwd[next + en + 1]) ok = 1;
          }
        }
        bwd[base + i] = ok;
      }
    }
    // Placement count, capped at cap + 1 (cap + 1 means "more than cap").
    const LIM = cap + 1;
    for (let i = 0; i <= L; i++) cnt[i] = fwd[i] ? 1 : 0;
    for (let j = 1; j <= k; j++) cnt[j * W1] = 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let c = 0;
        if (line[i - 1] !== FILLED) c = cnt[base + i - 1];
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) { if (fwd[s]) c += cnt[s]; }
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) c += cnt[prev + s - 1];
        }
        cnt[base + i] = c > LIM ? LIM : c;
      }
    }
    const count = cnt[k * W1 + L];
    // Cells every placement agrees on.
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) { this.canEmpty[c] = 0; continue; }
      let ce = 0;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] && bwd[j * W2 + c + 1]) { ce = 1; break; }
      }
      this.canEmpty[c] = ce;
    }
    const fillMark = this.fillMark;
    fillMark.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const next = (j + 1) * W2;
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        let left;
        if (j === 0) left = fwd[s] ? 1 : 0;
        else left = (s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1]) ? 1 : 0;
        if (!left) continue;
        const en = s + len;
        let right;
        if (j === k - 1) right = bwd[k * W2 + en] ? 1 : 0;
        else right = (en < L && line[en] !== FILLED && bwd[next + en + 1]) ? 1 : 0;
        if (!right) continue;
        fillMark[s]++;
        fillMark[en]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const fl = run > 0;
      const em = this.canEmpty[c] === 1;
      if (!fl && !em) return { ok: false, count: 0 };
      out[c] = fl && em ? UNKNOWN : fl ? FILLED : EMPTY;
    }
    return { ok: true, count };
  }

  // Propagate to a fixed point using the current dirty queue.
  // Returns 'solved' | 'stuck' | 'contradiction'.
  propagate() {
    const { W, H, grid, queue } = this;
    let qh = 0;
    while (qh < queue.length) {
      const id = queue[qh++];
      if (id < H) {
        const y = id;
        this.rowDirty[y] = 0;
        const base = y * W;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.line[x] = grid[base + x];
          if (grid[base + x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        const r = this.lineSolve(W, this.rows[y], 1e9);
        if (!r.ok) return 'contradiction';
        for (let x = 0; x < W; x++) {
          const v = this.out[x];
          if (v !== UNKNOWN && grid[base + x] === UNKNOWN) {
            this.setCell(base + x, v);
            if (!this.colDirty[x]) { this.colDirty[x] = 1; queue.push(H + x); }
          }
        }
      } else {
        const x = id - H;
        this.colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.line[y] = grid[y * W + x];
          if (grid[y * W + x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        const r = this.lineSolve(H, this.cols[x], 1e9);
        if (!r.ok) return 'contradiction';
        for (let y = 0; y < H; y++) {
          const v = this.out[y];
          if (v !== UNKNOWN && grid[y * W + x] === UNKNOWN) {
            this.setCell(y * W + x, v);
            if (!this.rowDirty[y]) { this.rowDirty[y] = 1; queue.push(y); }
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  // One trial: set cell to v and propagate from its row and column.
  trial(cell, v) {
    this.trials++;
    const cp = this.checkpoint();
    const x = cell % this.W;
    const y = (cell / this.W) | 0;
    this.setCell(cell, v);
    this.queue.length = 0;
    this.rowDirty.fill(0);
    this.colDirty.fill(0);
    this.rowDirty[y] = 1;
    this.colDirty[x] = 1;
    this.queue.push(y, this.H + x);
    const st = this.propagate();
    return { st, cp };
  }

  // Probe the given cells (each tried both ways) until a pass moves nothing or
  // maxPasses passes are done. A value that contradicts is ruled out; cells
  // both trials agree on are fixed. Returns 'solved' | 'contradiction' | 'stuck'.
  probeCells(cells, maxPasses) {
    const { grid } = this;
    for (let pass = 0; pass < maxPasses; pass++) {
      let moved = false;
      for (let ci = 0; ci < cells.length; ci++) {
        const cell = cells[ci];
        if (grid[cell] !== UNKNOWN) continue;
        if (this.trials >= this.probeBudget) return 'stuck';
        let t = this.trial(cell, FILLED);
        if (t.st === 'solved') return 'solved';
        if (t.st === 'contradiction') {
          this.restore(t.cp);
          const t2 = this.trial(cell, EMPTY);
          if (t2.st === 'contradiction') return 'contradiction';
          if (t2.st === 'solved') return 'solved';
          moved = true;
          continue;
        }
        const tA = this.trailLen;
        let aLen = 0;
        for (let i = t.cp; i < tA; i++) {
          const idx = this.trail[i];
          this.aList[aLen++] = idx;
          this.mark[idx] = grid[idx] + 1;
        }
        this.restore(t.cp);
        t = this.trial(cell, EMPTY);
        if (t.st === 'solved') {
          for (let j = 0; j < aLen; j++) this.mark[this.aList[j]] = 0;
          return 'solved';
        }
        if (t.st === 'contradiction') {
          for (let j = 0; j < aLen; j++) this.mark[this.aList[j]] = 0;
          this.restore(t.cp);
          const t2 = this.trial(cell, FILLED);
          if (t2.st === 'contradiction') return 'contradiction';
          if (t2.st === 'solved') return 'solved';
          moved = true;
          continue;
        }
        let nAgree = 0;
        for (let i = t.cp; i < this.trailLen; i++) {
          const idx = this.trail[i];
          if (this.mark[idx] === grid[idx] + 1) {
            this.agreeIdx[nAgree] = idx;
            this.agreeVal[nAgree] = grid[idx];
            nAgree++;
          }
        }
        for (let j = 0; j < aLen; j++) this.mark[this.aList[j]] = 0;
        this.restore(t.cp);
        if (nAgree > 0) {
          for (let j = 0; j < nAgree; j++) {
            const idx = this.agreeIdx[j];
            if (grid[idx] === UNKNOWN) this.setCell(idx, this.agreeVal[j]);
          }
          this.queue.length = 0;
          this.rowDirty.fill(0);
          this.colDirty.fill(0);
          for (let j = 0; j < nAgree; j++) {
            const idx = this.agreeIdx[j];
            this.dirtyCell(idx % this.W, (idx / this.W) | 0);
          }
          const st = this.propagate();
          if (st === 'contradiction') return 'contradiction';
          if (st === 'solved') return 'solved';
          moved = true;
        }
        if (this.trials >= this.probeBudget) return 'stuck';
      }
      if (!moved) return 'stuck';
    }
    return 'stuck';
  }

  // Full probing over every unknown cell.
  probe() {
    const cells = [];
    for (let i = 0; i < this.N; i++) if (this.grid[i] === UNKNOWN) cells.push(i);
    return this.probeCells(cells, Infinity);
  }

  // Unknown cells lying on a row or column with 1..maxUnk unknowns (deduped).
  tightCells(maxUnk) {
    const { W, H, grid } = this;
    const out = [];
    const tok = ++this.stampTok;
    const stamp = this.stamp;
    const add = (idx) => {
      if (stamp[idx] !== tok) { stamp[idx] = tok; out.push(idx); }
    };
    for (let y = 0; y < H; y++) {
      let unk = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) unk++;
      if (unk >= 1 && unk <= maxUnk) {
        for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) add(y * W + x);
      }
    }
    for (let x = 0; x < W; x++) {
      let unk = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) unk++;
      if (unk >= 1 && unk <= maxUnk) {
        for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) add(y * W + x);
      }
    }
    return out;
  }

  lineCount(isRow, idx, cap) {
    const { W, H, grid } = this;
    if (isRow) {
      const base = idx * W;
      for (let x = 0; x < W; x++) this.line[x] = grid[base + x];
      return this.lineSolve(W, this.rows[idx], cap);
    }
    for (let y = 0; y < H; y++) this.line[y] = grid[y * W + idx];
    return this.lineSolve(H, this.cols[idx], cap);
  }

  // All consistent placements of a line, as full line arrays (only called when
  // the count is known small). At most maxCount are returned.
  enumeratePlacements(isRow, idx, maxCount) {
    const { W, H, grid } = this;
    const L = isRow ? W : H;
    const clue = isRow ? this.rows[idx] : this.cols[idx];
    const cells = new Int8Array(L);
    if (isRow) {
      const b = idx * W;
      for (let x = 0; x < W; x++) cells[x] = grid[b + x];
    } else {
      for (let y = 0; y < H; y++) cells[y] = grid[y * W + idx];
    }
    const out = [];
    const cur = new Int8Array(L);
    const k = clue.length;
    const rec = (j, pos) => {
      if (out.length >= maxCount) return;
      if (j === k) {
        for (let i = pos; i < L; i++) if (cells[i] === FILLED) return;
        for (let i = pos; i < L; i++) cur[i] = EMPTY;
        out.push(cur.slice());
        return;
      }
      const len = clue[j];
      let minRest = 0;
      for (let t = j + 1; t < k; t++) minRest += clue[t] + 1;
      for (let s = pos; s + len + minRest <= L; s++) {
        let ok = true;
        for (let i = pos; i < s; i++) if (cells[i] === FILLED) { ok = false; break; }
        if (!ok) break;
        for (let i = s; i < s + len; i++) if (cells[i] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        for (let i = pos; i < s; i++) cur[i] = EMPTY;
        for (let i = s; i < s + len; i++) cur[i] = FILLED;
        if (j + 1 < k) {
          if (cells[s + len] === FILLED) continue;
          cur[s + len] = EMPTY;
          rec(j + 1, s + len + 1);
        } else {
          rec(j + 1, s + len);
        }
        if (out.length >= maxCount) return;
      }
    };
    rec(0, 0);
    return out;
  }

  solve(budget, probeBudget, probeDepth) {
    this.budget = budget;
    this.probeBudget = probeBudget;
    this.probeDepth = probeDepth;
    this.dirtyAll();
    return this.dfs(0);
  }

  dfs(depth) {
    this.nodes++;
    const st = this.propagate();
    if (st === 'contradiction') return false;
    if (st === 'solved') return true;
    if (this.work > this.budget) return false;
    if (depth <= this.probeDepth) {
      const ps = this.probe();
      if (ps === 'solved') return true;
      if (ps === 'contradiction') return false;
      if (this.work > this.budget) return false;
    } else {
      // Targeted probing at deeper nodes: cells on lines with few unknowns.
      const cells = this.tightCells(8);
      if (cells.length > 0) {
        const ps = this.probeCells(cells, 2);
        if (ps === 'solved') return true;
        if (ps === 'contradiction') return false;
        if (this.work > this.budget) return false;
      }
    }
    // Branch line: among the lines with the fewest unknowns, the one with the
    // smallest exact placement count in (1, 256].
    const { W, H, grid } = this;
    const cands = [];
    for (let y = 0; y < H; y++) {
      let unk = 0;
      let fx = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) { unk++; if (fx < 0) fx = x; }
      }
      if (unk > 0) cands.push({ isRow: true, idx: y, unk, fx });
    }
    for (let x = 0; x < W; x++) {
      let unk = 0;
      let fy = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) { unk++; if (fy < 0) fy = y; }
      }
      if (unk > 0) cands.push({ isRow: false, idx: x, unk, fy });
    }
    if (cands.length === 0) return false;
    cands.sort((a, b) => a.unk - b.unk);
    let best = null;
    let bestCount = Infinity;
    const LIM = Math.min(cands.length, 12);
    for (let i = 0; i < LIM; i++) {
      const c = cands[i];
      if (c.unk > 24) break;
      const r = this.lineCount(c.isRow, c.idx, 256);
      if (!r.ok) return false;
      if (r.count > 1 && r.count <= 256 && r.count < bestCount) {
        bestCount = r.count;
        best = c;
      }
    }
    if (!best) {
      // No line with a small exact placement count: branch on one cell of the
      // line with the fewest unknowns (filled first).
      const c = cands[0];
      const cell = c.isRow ? c.idx * W + c.fx : c.fy * W + c.idx;
      for (const v of [FILLED, EMPTY]) {
        const cp = this.checkpoint();
        this.setCell(cell, v);
        this.queue.length = 0;
        this.rowDirty.fill(0);
        this.colDirty.fill(0);
        this.dirtyCell(cell % W, (cell / W) | 0);
        if (this.dfs(depth + 1)) return true;
        this.restore(cp);
        if (this.work > this.budget) return false;
      }
      return false;
    }
    // Probe the branch line's unknown cells first: it fixes cells and shrinks
    // the placement list before we enumerate it.
    {
      const bcells = [];
      if (best.isRow) {
        const base = best.idx * W;
        for (let x = 0; x < W; x++) if (grid[base + x] === UNKNOWN) bcells.push(base + x);
      } else {
        for (let y = 0; y < H; y++) if (grid[y * W + best.idx] === UNKNOWN) bcells.push(y * W + best.idx);
      }
      if (bcells.length > 0) {
        const ps = this.probeCells(bcells, 1);
        if (ps === 'solved') return true;
        if (ps === 'contradiction') return false;
        if (this.work > this.budget) return false;
      }
    }
    const placements = this.enumeratePlacements(best.isRow, best.idx, 300);
    if (placements.length === 0 || placements.length > 256) return false;
    for (const p of placements) {
      const cp = this.checkpoint();
      if (best.isRow) {
        const base = best.idx * W;
        for (let x = 0; x < W; x++) if (grid[base + x] === UNKNOWN) this.setCell(base + x, p[x]);
      } else {
        for (let y = 0; y < H; y++) if (grid[y * W + best.idx] === UNKNOWN) this.setCell(y * W + best.idx, p[y]);
      }
      this.dirtyLine(best.isRow, best.idx);
      if (this.dfs(depth + 1)) return true;
      this.restore(cp);
      if (this.work > this.budget) return false;
    }
    return false;
  }
}

// Work budgets per puzzle, by size. Small and medium puzzles are solved exactly
// well inside their budgets; the 60-70 puzzles are loose random instances whose
// lines carry hundreds of millions of placements, so propagation and probing
// barely move them and a bounded exact search is a lottery ticket: they get a
// small budget so the whole set still finishes far inside the 60-second wall.
function budgetsFor(W, H) {
  const N = W * H;
  if (N <= 2500) return { work: 400000, probeTrials: 300000, probeDepth: 0 };
  return { work: 60000, probeTrials: 0, probeDepth: -1 };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const GLOBAL_WORK_CAP = 700000;
let totalWork = 0;

for (const id of readdirSync(I).sort()) {
  // One bad instance must never kill the whole run: fall back to an all-empty
  // grid in the stated format (0 points for that instance, the rest unaffected).
  let puzzle = null;
  try {
    puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  } catch {
    puzzle = null;
  }
  if (puzzle === null) {
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), '');
    continue;
  }
  const solver = new Solver(puzzle.width, puzzle.height, puzzle.rows, puzzle.cols);
  let b = budgetsFor(puzzle.width, puzzle.height);
  if (totalWork > GLOBAL_WORK_CAP) b = { work: 5000, probeTrials: 0, probeDepth: -1 };
  solver.solve(b.work, b.probeTrials, b.probeDepth);
  totalWork += solver.work;
  const lines = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += solver.grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
