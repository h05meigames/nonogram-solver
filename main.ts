// Nonogram solver, written from scratch for make.fun bounty
// "Build the best nonogram solver, 2 December 2026" (nonogram-solver-01-run-20261202).
//
// Answers a whole set (10 instances) in one run: node main.ts reads
// $MAKEFUN_INPUT_DIR/<id>/puzzle.txt and writes $MAKEFUN_OUTPUT_DIR/<id>/solution.txt.
// puzzle.txt: "<width> <height>", then one line of block lengths per row (top to
// bottom), then one per column (left to right); an empty clue is written "0".
// solution.txt: one line per row, '#' filled and '.' empty.
//
// Method, all deterministic (no clock, no randomness, budgets counted in work):
//   1. Exact line solving: for each row and column, prefix/suffix dynamic
//      programming over the clue finds the cells every placement agrees on.
//      Lines are re-solved to a fixed point over a worklist.
//   2. Placement probing (v2): a line with only a few placements is tried
//      placement by placement; a placement that contradicts is eliminated,
//      cells every surviving placement agrees on are forced.
//   3. Probing: every unknown cell is tried filled and empty (on copies, with
//      line solving); a value that contradicts is ruled out, and cells both
//      trials agree on are forced. Passes repeat while they keep paying off.
//   4. Depth-first search over whole line placements (v2): the search
//      branches on the placements of the line with the fewest placements
//      (when that number is small), setting a whole line at once instead of
//      a single cell; only when every line has many placements does it fall
//      back to single-cell branching on the most constrained line.
// A puzzle with more than one solution is answered with the first one found;
// a puzzle with no solution, or one whose search budget runs out, is answered
// with its propagated partial grid (unknown cells empty), still in the stated
// format. Work is budgeted in line solves, shared across the set and capped
// per puzzle (a puzzle probing leaves mostly unknown gets only a small lottery
// search budget), so a run always finishes well inside the wall budget and
// two runs write byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Work budget, counted in line solves (deterministic, never wall-clock time).
const WORK_PER_PUZZLE = 150000;
const WORK_TOTAL = 300000;
// A puzzle left with this many unknown cells after probing is out of reach of
// single-cell search, so its search gets only a small lottery budget.
const HOPELESS_UNKNOWN = 1000;
const DFS_LOTTERY_WORK = 10000;
let workUsed = 0;

// ---- puzzle parsing -------------------------------------------------------
function parsePuzzle(text) {
  const raw = text.split('\n');
  while (raw.length > 0 && raw[raw.length - 1].trim() === '') raw.pop();
  const [width, height] = raw[0].trim().split(/\s+/).map(Number);
  const clue = (line) => {
    const t = (line ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let y = 0; y < height; y++) rows.push(clue(raw[1 + y]));
  const cols = [];
  for (let x = 0; x < width; x++) cols.push(clue(raw[1 + height + x]));
  return { width, height, rows, cols };
}

// ---- exact line solving ---------------------------------------------------
// cells: Int8Array of length n (UNKNOWN/EMPTY/FILLED), blocks: clue run lengths.
// out: Int8Array of length n, filled with the forced value per cell (UNKNOWN
// where the line does not force the cell). Returns false when the line admits no
// placement at all (contradiction), true otherwise.
//
// Three tables, all derived from the clue and the known cells:
//   L[k][i]: blocks 0..k-1 fit in cells[0..i)
//   P[k][s]: blocks 0..k-1 fit in cells[0..s) with cell s-1 empty (s == 0: k == 0)
//   R[k][i]: blocks k..m-1 fit in cells[i..n)
function solveLine(cells, blocks, out, n) {
  const m = blocks.length;
  const W = n + 1;
  const L = new Uint8Array((m + 1) * W);
  const P = new Uint8Array((m + 1) * W);
  const R = new Uint8Array((m + 1) * W);
  const filledPre = new Int32Array(n + 1);
  const emptyPre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    filledPre[i + 1] = filledPre[i] + (cells[i] === FILLED ? 1 : 0);
    emptyPre[i + 1] = emptyPre[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledPre[b] - filledPre[a] === 0;
  const noEmpty = (a, b) => emptyPre[b] - emptyPre[a] === 0;

  for (let i = 0; i <= n; i++) L[i] = noFilled(0, i) ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const b = blocks[k - 1];
    const base = k * W;
    const prev = (k - 1) * W;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== FILLED && L[base + i - 1]) v = 1;
      else if (i >= b && noEmpty(i - b, i)) {
        if (i - b === 0) {
          if (k === 1) v = 1;
        } else if (cells[i - b - 1] !== FILLED && L[prev + i - b - 1]) v = 1;
      }
      L[base + i] = v;
    }
  }

  for (let s = 0; s <= n; s++) P[s] = noFilled(0, s) ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const b = blocks[k - 1];
    const base = k * W;
    const prev = (k - 1) * W;
    for (let s = 1; s <= n; s++) {
      let v = 0;
      if (cells[s - 1] !== FILLED && P[base + s - 1]) v = 1;
      else if (
        s - 1 - b >= 0 &&
        noEmpty(s - 1 - b, s - 1) &&
        cells[s - 1] !== FILLED &&
        P[prev + s - 1 - b]
      ) {
        v = 1;
      }
      P[base + s] = v;
    }
  }

  for (let i = 0; i <= n; i++) R[m * W + i] = noFilled(i, n) ? 1 : 0;
  for (let k = m - 1; k >= 0; k--) {
    const b = blocks[k];
    const base = k * W;
    const next = (k + 1) * W;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== FILLED && R[base + i + 1]) v = 1;
      else if (i + b <= n && noEmpty(i, i + b)) {
        if (i + b === n) {
          if (k === m - 1) v = 1;
        } else if (cells[i + b] !== FILLED && R[next + i + b + 1]) v = 1;
      }
      R[base + i] = v;
    }
  }

  if (!L[m * W + n]) return false;
  for (let j = 0; j < n; j++) {
    let canF = false;
    let canE = false;
    if (cells[j] !== FILLED) {
      for (let k = 0; k <= m; k++) {
        if (L[k * W + j] && R[k * W + j + 1]) {
          canE = true;
          break;
        }
      }
    }
    for (let k = 0; k < m && !canF; k++) {
      const b = blocks[k];
      const sMin = Math.max(0, j - b + 1);
      const sMax = Math.min(j, n - b);
      for (let s = sMin; s <= sMax; s++) {
        if (!noEmpty(s, s + b)) continue;
        if (!P[k * W + s]) continue;
        const e = s + b;
        if (e === n) {
          if (k + 1 === m) {
            canF = true;
            break;
          }
        } else if (cells[e] !== FILLED && R[(k + 1) * W + e + 1]) {
          canF = true;
          break;
        }
      }
    }
    if (!canF && !canE) return false;
    out[j] = canF && !canE ? FILLED : !canF && canE ? EMPTY : UNKNOWN;
  }
  return true;
}

// ---- placements of one line (v2) ------------------------------------------
// countPlacements: how many placements of `blocks` fit `cells`
// (UNKNOWN/EMPTY/FILLED), capped at cap+1 (returns cap+1 when there are more).
// Forward DP over blocks x prefix, counting with the cap so the numbers stay
// small; each call counts as one unit of work.
function countPlacements(cells, blocks, cap) {
  workUsed++;
  const n = cells.length;
  const m = blocks.length;
  const W = n + 1;
  const filledPre = new Int32Array(n + 1);
  const emptyPre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    filledPre[i + 1] = filledPre[i] + (cells[i] === FILLED ? 1 : 0);
    emptyPre[i + 1] = emptyPre[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledPre[b] - filledPre[a] === 0;
  const noEmpty = (a, b) => emptyPre[b] - emptyPre[a] === 0;
  const LIM = cap + 1;
  const T = new Float64Array((m + 1) * W);
  for (let i = 0; i <= n; i++) T[i] = noFilled(0, i) ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const b = blocks[k - 1];
    const base = k * W;
    const pb = (k - 1) * W;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== FILLED) v += T[base + i - 1];
      if (i >= b && noEmpty(i - b, i)) {
        if (i - b === 0) {
          if (k === 1) v += 1;
        } else if (cells[i - b - 1] !== FILLED) v += T[pb + i - b - 1];
      }
      T[base + i] = v > LIM ? LIM : v;
    }
  }
  return Math.min(T[m * W + n], LIM);
}

// Suffix feasibility table R[k][i]: blocks k..m-1 fit in cells[i..n).
// Same recurrence as solveLine's R table.
function suffixTable(cells, blocks) {
  const n = cells.length;
  const m = blocks.length;
  const W = n + 1;
  const R = new Uint8Array((m + 1) * W);
  const filledPre = new Int32Array(n + 1);
  const emptyPre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    filledPre[i + 1] = filledPre[i] + (cells[i] === FILLED ? 1 : 0);
    emptyPre[i + 1] = emptyPre[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledPre[b] - filledPre[a] === 0;
  const noEmpty = (a, b) => emptyPre[b] - emptyPre[a] === 0;
  for (let i = 0; i <= n; i++) R[m * W + i] = noFilled(i, n) ? 1 : 0;
  for (let k = m - 1; k >= 0; k--) {
    const b = blocks[k];
    const base = k * W;
    const next = (k + 1) * W;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== FILLED && R[base + i + 1]) v = 1;
      else if (i + b <= n && noEmpty(i, i + b)) {
        if (i + b === n) {
          if (k === m - 1) v = 1;
        } else if (cells[i + b] !== FILLED && R[next + i + b + 1]) v = 1;
      }
      R[base + i] = v;
    }
  }
  return R;
}

// enumPlacements: every placement of `blocks` that fits `cells`, each as an
// Int8Array of FILLED/EMPTY of length n. Caller must have counted first and
// only call this when the count is small (<= limit). Returns null if the
// backtracking exceeds `stepBudget` steps (caller then falls back).
function enumPlacements(cells, blocks, limit, stepBudget) {
  workUsed++;
  const n = cells.length;
  const m = blocks.length;
  const R = suffixTable(cells, blocks);
  const W = n + 1;
  const filledPre = new Int32Array(n + 1);
  const emptyPre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    filledPre[i + 1] = filledPre[i] + (cells[i] === FILLED ? 1 : 0);
    emptyPre[i + 1] = emptyPre[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledPre[b] - filledPre[a] === 0;
  const noEmpty = (a, b) => emptyPre[b] - emptyPre[a] === 0;
  const out = [];
  const cur = new Int8Array(n).fill(EMPTY);
  let steps = 0;
  function rec(k, pos) {
    if (out.length >= limit) return true;
    if (++steps > stepBudget) return false;
    if (k === m) {
      if (!noFilled(pos, n)) return true;
      for (let i = pos; i < n; i++) cur[i] = EMPTY;
      out.push(cur.slice());
      return true;
    }
    const b = blocks[k];
    for (let s = pos; s + b <= n; s++) {
      if (!noFilled(pos, s)) break;
      if (!noEmpty(s, s + b)) continue;
      for (let i = pos; i < s; i++) cur[i] = EMPTY;
      for (let i = s; i < s + b; i++) cur[i] = FILLED;
      if (s + b === n) {
        if (k + 1 !== m) continue;
        out.push(cur.slice());
        if (out.length >= limit) return true;
        continue;
      }
      // Separator cell after the block must not be a known FILLED cell,
      // and the remaining blocks must fit after it.
      if (cells[s + b] === FILLED) continue;
      if (!R[(k + 1) * W + s + b + 1]) continue;
      cur[s + b] = EMPTY;
      if (!rec(k + 1, s + b + 1)) return false;
      if (out.length >= limit) return true;
    }
    return true;
  }
  if (!rec(0, 0)) return null;
  return out;
}

// ---- propagation to a fixed point -----------------------------------------
// Solves lines over a worklist, applying forced cells and re-solving only the
// lines that cross a newly forced cell, until nothing changes. dirtyIds, when
// given, is the starting set of line ids (0..H-1 rows, H..H+W-1 columns);
// otherwise every line starts dirty. Mutates grid in place. Counts each line
// solve as one unit of work. A grid that ends with no unknown cell has had
// every line verified by the solves above (a line is solved whenever one of
// its cells changes, and the starting grid is already settled).
function propagate(grid, W, H, rows, cols, dirtyIds) {
  const totalLines = H + W;
  const inQueue = new Uint8Array(totalLines);
  const queue = [];
  let head = 0;
  const start = dirtyIds ?? Array.from({ length: totalLines }, (_, i) => i);
  for (const id of start) {
    if (!inQueue[id]) {
      queue.push(id);
      inQueue[id] = 1;
    }
  }
  const lineBuf = new Int8Array(Math.max(W, H));
  const forcedBuf = new Int8Array(Math.max(W, H));
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
  while (head < queue.length) {
    const id = queue[head++];
    inQueue[id] = 0;
    const isRow = id < H;
    const n = isRow ? W : H;
    const blocks = isRow ? rows[id] : cols[id - H];
    if (isRow) {
      const base = id * W;
      for (let x = 0; x < W; x++) lineBuf[x] = grid[base + x];
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + x];
    }
    workUsed++;
    if (!solveLine(lineBuf, blocks, forcedBuf, n)) {
      return { status: 'contradiction', unknown };
    }
    for (let i = 0; i < n; i++) {
      const v = forcedBuf[i];
      if (v === UNKNOWN || lineBuf[i] !== UNKNOWN) continue;
      const gy = isRow ? id : i;
      const gx = isRow ? i : id - H;
      grid[gy * W + gx] = v;
      unknown--;
      const cross = isRow ? H + gx : gy;
      if (!inQueue[cross]) {
        queue.push(cross);
        inQueue[cross] = 1;
      }
    }
  }
  return { status: unknown === 0 ? 'solved' : 'stuck', unknown };
}

// ---- probing ---------------------------------------------------------------
// Line solving, then every unknown cell tried filled and empty: a value that
// contradicts is ruled out (the other value, with all its consequences, is
// adopted), and cells both trials agree on are forced. Passes repeat while
// they keep paying off (a pass that sets far fewer cells than the work it
// spent ends probing). Mutates grid in place. Returns the settle status and
// how many cells probing determined.
function probe(grid, W, H, rows, cols, workCap) {
  const start = propagate(grid, W, H, rows, cols, null);
  if (start.status !== 'stuck') return start;
  // v2: placement probing first — it settles whole lines at once where a
  // line has only a few placements, which cell probing cannot see.
  const pl = probeLines(grid, W, H, rows, cols, workCap);
  if (pl.status !== 'stuck') return pl;
  let determined = 0;
  for (let pass = 0; pass < 10; pass++) {
    const passWorkBefore = workUsed;
    const passDeterminedBefore = determined;
    let moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (workUsed >= workCap) return { status: 'stuck', unknown: countUnknown(grid) };
      if (grid[cell] !== UNKNOWN) continue;
      const y = (cell / W) | 0;
      const x = cell % W;
      const dirty = [y, H + x];
      const a = grid.slice();
      a[cell] = FILLED;
      const ra = propagate(a, W, H, rows, cols, dirty);
      if (ra.status === 'solved') {
        grid.set(a);
        return { status: 'solved', unknown: 0 };
      }
      const b = grid.slice();
      b[cell] = EMPTY;
      const rb = propagate(b, W, H, rows, cols, dirty);
      if (rb.status === 'solved' && ra.status === 'contradiction') {
        grid.set(b);
        return { status: 'solved', unknown: 0 };
      }
      if (ra.status === 'contradiction' && rb.status === 'contradiction') {
        return { status: 'contradiction', unknown: countUnknown(grid) };
      }
      if (ra.status === 'contradiction') {
        determined += countNew(grid, b);
        grid.set(b);
        moved = true;
      } else if (rb.status === 'contradiction') {
        determined += countNew(grid, a);
        grid.set(a);
        moved = true;
      } else {
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a[i] !== UNKNOWN && a[i] === b[i]) {
            grid[i] = a[i];
            changed = true;
            determined++;
          }
        }
        if (changed) {
          moved = true;
          const r = propagate(grid, W, H, rows, cols, null);
          if (r.status !== 'stuck') return r;
        }
      }
      if (moved && workUsed >= workCap) return { status: 'stuck', unknown: countUnknown(grid) };
    }
    if (!moved) break;
    const passWork = workUsed - passWorkBefore;
    const passSet = determined - passDeterminedBefore;
    if (passSet * 1000 < passWork) break;
  }
  return { status: 'stuck', unknown: countUnknown(grid) };
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Cells the adopted trial grid determined that the base grid had not.
function countNew(base, trial) {
  let n = 0;
  for (let i = 0; i < base.length; i++) {
    if (base[i] === UNKNOWN && trial[i] !== UNKNOWN) n++;
  }
  return n;
}

// Dirty lines for a whole-line placement: the line itself plus every line
// crossing it (a placement sets many cells at once, so every crossing line
// must be re-solved — queuing only the placed line would leave
// contradictions in the crossing lines undetected).
function placementDirty(id, W, H) {
  const dirty = [id];
  if (id < H) {
    for (let x = 0; x < W; x++) dirty.push(H + x);
  } else {
    for (let y = 0; y < H; y++) dirty.push(y);
  }
  return dirty;
}

// ---- line helpers for placement branching (v2) ---------------------------
// Copy line `id` (0..H-1 rows, H..H+W-1 columns) out of the grid.
function extractLine(grid, W, H, id, buf) {
  if (id < H) {
    const base = id * W;
    for (let x = 0; x < W; x++) buf[x] = grid[base + x];
  } else {
    const x = id - H;
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
  }
  return buf;
}

// Write a placement (FILLED/EMPTY per cell of the line) into the grid;
// cells already known agree with it by construction.
function applyPlacement(grid, W, H, id, placement) {
  if (id < H) {
    const base = id * W;
    for (let x = 0; x < W; x++) grid[base + x] = placement[x];
  } else {
    const x = id - H;
    for (let y = 0; y < H; y++) grid[y * W + x] = placement[y];
  }
}

// Lines ordered by fewest unknown cells first (only lines with unknowns),
// at most `limit` of them. Deterministic: ties keep line-id order.
function mostConstrainedLines(grid, W, H, limit) {
  const scored = [];
  for (let y = 0; y < H; y++) {
    let c = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) c++;
    if (c > 0) scored.push([c, y]);
  }
  for (let x = 0; x < W; x++) {
    let c = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) c++;
    if (c > 0) scored.push([c, H + x]);
  }
  scored.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  return scored.slice(0, limit).map((s) => s[1]);
}

// Placement probing (v2): for the most constrained lines with few
// placements, try every placement; a placement that contradicts is out, a
// lone survivor is applied whole, and cells every survivor agrees on are
// forced. Repeats while it keeps setting cells. Returns the settle status.
function probeLines(grid, W, H, rows, cols, workCap) {
  const lineBuf = new Int8Array(Math.max(W, H));
  for (let pass = 0; pass < 6; pass++) {
    let moved = false;
    for (const id of mostConstrainedLines(grid, W, H, 12)) {
      if (workUsed >= workCap) return { status: 'stuck', unknown: countUnknown(grid) };
      const isRow = id < H;
      const n = isRow ? W : H;
      const blocks = isRow ? rows[id] : cols[id - H];
      extractLine(grid, W, H, id, lineBuf);
      const count = countPlacements(lineBuf.subarray(0, n), blocks, 9);
      if (count < 2 || count > 8) continue;
      const placements = enumPlacements(lineBuf.subarray(0, n), blocks, 8, 20000);
      if (placements === null || placements.length !== count) continue;
      const survivors = [];
      for (const p of placements) {
        if (workUsed >= workCap) return { status: 'stuck', unknown: countUnknown(grid) };
        const trial = grid.slice();
        applyPlacement(trial, W, H, id, p);
        const r = propagate(trial, W, H, rows, cols, placementDirty(id, W, H));
        if (r.status === 'solved') {
          grid.set(trial);
          return { status: 'solved', unknown: 0 };
        }
        if (r.status !== 'contradiction') survivors.push(trial);
      }
      if (survivors.length === 0) return { status: 'contradiction', unknown: countUnknown(grid) };
      if (survivors.length === 1) {
        grid.set(survivors[0]);
        moved = true;
        continue;
      }
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const v = survivors[0][i];
        if (v === UNKNOWN) continue;
        let agree = true;
        for (let s = 1; s < survivors.length; s++) {
          if (survivors[s][i] !== v) {
            agree = false;
            break;
          }
        }
        if (agree) {
          grid[i] = v;
          changed = true;
        }
      }
      if (changed) {
        moved = true;
        const r = propagate(grid, W, H, rows, cols, null);
        if (r.status !== 'stuck') return r;
      }
    }
    if (!moved) break;
  }
  return { status: 'stuck', unknown: countUnknown(grid) };
}

// Pick the DFS branch line (v2): among the most constrained lines, the one
// with the fewest placements (counted with cap BRANCH_MAX+1). Returns
// {id, placements} when that count is 2..BRANCH_MAX, else null (caller falls
// back to single-cell branching).
const BRANCH_MAX = 64;
function pickBranchLine(grid, W, H, rows, cols) {
  const lineBuf = new Int8Array(Math.max(W, H));
  let best = null;
  for (const id of mostConstrainedLines(grid, W, H, 10)) {
    const isRow = id < H;
    const n = isRow ? W : H;
    const blocks = isRow ? rows[id] : cols[id - H];
    extractLine(grid, W, H, id, lineBuf);
    const count = countPlacements(lineBuf.subarray(0, n), blocks, BRANCH_MAX);
    if (count >= 2 && count <= BRANCH_MAX && (best === null || count < best.count)) {
      best = { id, count };
      if (count === 2) break;
    }
  }
  if (best === null) return null;
  const isRow = best.id < H;
  const n = isRow ? W : H;
  const blocks = isRow ? rows[best.id] : cols[best.id - H];
  extractLine(grid, W, H, best.id, lineBuf);
  const placements = enumPlacements(lineBuf.subarray(0, n), blocks, BRANCH_MAX, 50000);
  if (placements === null || placements.length !== best.count) return null;
  return { id: best.id, placements };
}

// ---- branching ------------------------------------------------------------
// The line with the fewest unknown cells (> 0); its first unknown cell.
// Rows are scanned before columns, so ties resolve deterministically.
function pickBranchCell(grid, W, H) {
  let bestCell = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let count = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        count++;
        if (first === -1) first = y * W + x;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestCell = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let count = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        count++;
        if (first === -1) first = y * W + x;
      }
    }
    if (count > 0 && count < bestCount) {
      bestCount = count;
      bestCell = first;
    }
  }
  return bestCell;
}

// ---- one puzzle ------------------------------------------------------------
function solvePuzzle(puzzle) {
  const { width: W, height: H, rows, cols } = puzzle;
  const puzzleCap = Math.min(workUsed + WORK_PER_PUZZLE, WORK_TOTAL);
  const start = new Int8Array(W * H).fill(UNKNOWN);
  const settled = probe(start, W, H, rows, cols, puzzleCap);
  if (settled.status === 'contradiction') return { grid: start, solved: false };
  if (settled.status === 'solved') return { grid: start, solved: true };
  // Search budget for this puzzle: a puzzle probing left mostly unknown gets
  // only a lottery budget, so one hopeless puzzle cannot eat the set's wall.
  const dfsCap =
    settled.unknown > HOPELESS_UNKNOWN ? DFS_LOTTERY_WORK : WORK_PER_PUZZLE;
  const dfsPuzzleCap = Math.min(workUsed + dfsCap, WORK_TOTAL);
  // Iterative depth-first search. A frame branches either over the
  // placements of one line (v2: `placements`, whole line at once) or over a
  // single cell (FILLED first, then EMPTY).
  const stack = [{ grid: start, cell: -1, next: 0, placements: null, lineId: -1 }];
  while (stack.length > 0) {
    if (workUsed >= dfsPuzzleCap) return { grid: stack[stack.length - 1].grid, solved: false };
    const frame = stack[stack.length - 1];
    if (frame.placements === null && frame.cell === -1) {
      const branch = pickBranchLine(frame.grid, W, H, rows, cols);
      if (branch !== null) {
        frame.placements = branch.placements;
        frame.lineId = branch.id;
      } else {
        frame.cell = pickBranchCell(frame.grid, W, H);
        if (frame.cell === -1) return { grid: frame.grid, solved: true };
      }
    }
    if (frame.placements !== null) {
      if (frame.next >= frame.placements.length) {
        stack.pop();
        continue;
      }
      const placement = frame.placements[frame.next++];
      const child = frame.grid.slice();
      applyPlacement(child, W, H, frame.lineId, placement);
      const res = propagate(child, W, H, rows, cols, placementDirty(frame.lineId, W, H));
      if (res.status === 'contradiction') continue;
      if (res.status === 'solved') return { grid: child, solved: true };
      stack.push({ grid: child, cell: -1, next: 0, placements: null, lineId: -1 });
      continue;
    }
    if (frame.next >= 2) {
      stack.pop();
      continue;
    }
    const value = frame.next === 0 ? FILLED : EMPTY;
    frame.next++;
    const child = frame.grid.slice();
    child[frame.cell] = value;
    const y = (frame.cell / W) | 0;
    const x = frame.cell % W;
    const res = propagate(child, W, H, rows, cols, [y, H + x]);
    if (res.status === 'contradiction') continue;
    if (res.status === 'solved') return { grid: child, solved: true };
    stack.push({ grid: child, cell: -1, next: 0, placements: null, lineId: -1 });
  }
  return { grid: start, solved: false };
}

// ---- whole set ---------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  let puzzle;
  try {
    puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  } catch {
    continue;
  }
  let grid;
  try {
    grid = solvePuzzle(puzzle).grid;
  } catch {
    grid = new Int8Array(puzzle.width * puzzle.height).fill(UNKNOWN);
  }
  const lines = [];
  for (let y = 0; y < puzzle.height; y++) {
    let s = '';
    for (let x = 0; x < puzzle.width; x++) {
      s += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    lines.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
