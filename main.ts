// Nonogram solver: exact line DP + dirty propagation + probing + line branching.
// Deterministic: budgets are counted in DP work, never by the clock, random or env.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';

const WHITE = 1, BLACK = 2;
const TOTAL = 1280000000;

function makeSolver(w, h, clues, tot) {
  const size = w * h, n = w + h;
  const grid = new Uint8Array(size);
  const trail = new Int32Array(size);
  let top = 0;
  const rowOf = new Int16Array(size), colOf = new Int16Array(size);
  const lines = [];
  let maxLen = 0, maxK = 0;
  for (let id = 0; id < n; id++) {
    const row = id < h, len = row ? w : h, runs = clues[id], k = runs.length;
    const cells = new Int32Array(len);
    for (let i = 0; i < len; i++) {
      const p = row ? id * w + i : i * w + id - h;
      cells[i] = p;
      if (row) rowOf[p] = id; else colOf[p] = id;
    }
    const minS = new Int16Array(k), maxS = new Int16Array(k);
    let acc = 0, need = 0;
    for (let j = 0; j < k; j++) { minS[j] = acc; acc += runs[j] + 1; }
    for (let j = k - 1; j >= 0; j--) { maxS[j] = len - need - runs[j]; need += runs[j] + 1; }
    lines.push({ runs, k, len, cells, row, minS, maxS, ways: 0, free: len });
    if (len > maxLen) maxLen = len;
    if (k > maxK) maxK = k;
  }
  const S = maxLen + 2; // stride for DP tables over the padded line (len + sentinel)
  const f = new Float64Array((maxK + 1) * S), b = new Float64Array((maxK + 1) * S);
  const diff = new Float64Array(S), bw = new Float64Array(maxLen);
  const wOk = new Uint8Array(S), bOk = new Uint8Array(S), badB = new Int16Array(S + 1), wBad = new Int16Array(S + 1);
  const rowP = new Float64Array(size), colP = new Float64Array(size);
  const snap = new Int32Array(size), snapVal = new Uint8Array(size);
  const q = [], pending = new Uint8Array(n);
  let qh = 0, stamp = 0, work = 0, limit = 0, over = false, variant = 0;
  // Conflict analysis: cause[p] records how a cell was set (-1 branch/probe
  // fix, -2 root fix, a line id, or -3-q for an arc fired by cell q), and
  // trailPos[p] its trail index. latestCause() traces a contradiction back to
  // the deepest branch decision; jumpTarget is its trail index, rootTop the
  // trail index where the search began.
  const cause = new Int32Array(size), trailPos = new Int32Array(size), seen = new Int32Array(size);
  let curCause = -2, jumpTarget = -1, rootTop = 0, seenStamp = 0;
  let conflictLine = -1, conflictA = 0, conflictB = 0;
  // Learned implications, stored as contrapositives: an arc keyed by the
  // negation of a consequent literal points at the negation of its assumption,
  // so firing it when a cell is set against a learned consequent forces the
  // assumption cell the other way. Learned only from root probes.
  const arcLimit = size >= 800 ? 360000 : 0;
  const arcHead = new Int32Array(2 * size + 2);
  const arcNext = new Int32Array(arcLimit + 1);
  const arcTarget = new Int32Array(arcLimit + 1);
  let edge = 0, checked = 0;
  const pat = new Uint8Array(maxLen);

  function charge(c) {
    work += c;
    tot.left -= c;
    if (work > limit || tot.left < 0) over = true;
  }
  function enqueue(id) {
    if (!pending[id]) { pending[id] = 1; q.push(id); }
  }
  function setCell(p, v) {
    grid[p] = v;
    cause[p] = curCause;
    trailPos[p] = top;
    trail[top++] = p;
    enqueue(rowOf[p]);
    enqueue(colOf[p]);
  }
  function undo(mark) {
    while (top > mark) {
      const p = trail[--top];
      grid[p] = 0;
      enqueue(rowOf[p]);
      enqueue(colOf[p]);
    }
    if (checked > mark) checked = mark;
  }
  // Record what one probe trial implied: for every cell it fixed, store the
  // contrapositive arc (not-consequent -> not-assumption).
  function learn(mark, aLit) {
    for (let i = mark + 1; i < top && edge < arcLimit; i++) {
      const p = trail[i];
      const key = p * 2 + 2 - grid[p];
      arcTarget[++edge] = aLit ^ 1;
      arcNext[edge] = arcHead[key];
      arcHead[key] = edge;
    }
  }
  // Trace a contradiction back to the deepest branch decision involved: mark
  // the conflicting line's cells, then walk the trail backwards, expanding
  // each marked cell through its cause (line -> that line's earlier cells,
  // arc -> its source cell) until a branch decision is reached.
  function latestCause() {
    const token = ++seenStamp;
    function markLine(id, before) {
      const { cells, len } = lines[id];
      for (let i = 0; i < len; i++) {
        const p = cells[i];
        if (grid[p] && trailPos[p] < before) seen[p] = token;
      }
    }
    if (conflictLine >= 0) markLine(conflictLine, top);
    else { seen[conflictA] = token; seen[conflictB] = token; }
    for (let i = top - 1; i >= rootTop; i--) {
      const p = trail[i];
      if (seen[p] !== token) continue;
      const c = cause[p];
      if (c === -1) return i;
      if (c === -2) continue;
      if (c < -2) seen[-c - 3] = token;
      else markLine(c, i);
    }
    return rootTop - 1;
  }
  // Fill f/b tables for a line; return total placement count. bw[i] = placements
  // where cell i is black. Closed-prefix f (last cell white) + open suffix b,
  // over the line padded with one forced-white sentinel cell at the end.
  function tables(li) {
    const L = lines[li], { runs, k, len, cells } = L, M = len + 1;
    for (let i = 0; i < len; i++) {
      wOk[i] = grid[cells[i]] !== BLACK ? 1 : 0;
      bOk[i] = grid[cells[i]] !== WHITE ? 1 : 0;
    }
    wOk[len] = 1; bOk[len] = 0; wOk[M] = 0; bOk[M] = 0;
    badB[0] = 0; wBad[0] = 0;
    for (let i = 0; i <= M; i++) {
      badB[i + 1] = badB[i] + (bOk[i] ? 0 : 1);
      wBad[i + 1] = wBad[i] + (wOk[i] ? 0 : 1);
    }
    charge((k + 1) * S * 2);
    f.fill(0, 0, (k + 1) * S);
    b.fill(0, 0, (k + 1) * S);
    f[0] = 1;
    for (let i = 1; i <= M; i++) f[i] = wOk[i - 1] ? f[i - 1] : 0;
    for (let j = 1; j <= k; j++) {
      const r = runs[j - 1], off = j * S, poff = (j - 1) * S;
      for (let i = 1; i <= M; i++) {
        if (!wOk[i - 1]) { f[off + i] = 0; continue; }
        let v = f[off + i - 1];
        const s = i - 1 - r;
        if (s >= 0 && badB[i - 1] - badB[s] === 0) v += f[poff + s];
        f[off + i] = v;
      }
    }
    b[k * S + M] = 1;
    for (let i = M - 1; i >= 0; i--) b[k * S + i] = wOk[i] ? b[k * S + i + 1] : 0;
    for (let j = k - 1; j >= 0; j--) {
      const r = runs[j], off = j * S, noff = (j + 1) * S;
      for (let i = M - 1; i >= 0; i--) {
        let v = wOk[i] ? b[off + i + 1] : 0;
        if (i + r <= len && badB[i + r] - badB[i] === 0 && wOk[i + r]) v += b[noff + i + r + 1];
        b[off + i] = v;
      }
    }
    const W = f[k * S + M];
    diff.fill(0, 0, M + 1);
    for (let j = 0; j < k; j++) {
      const r = runs[j], off = j * S, noff = (j + 1) * S;
      for (let s = L.minS[j]; s <= L.maxS[j]; s++) {
        if (badB[s + r] - badB[s] !== 0 || !wOk[s + r]) continue;
        const fv = f[off + s], bv = b[noff + s + r + 1];
        if (fv > 0 && bv > 0) { const v = fv * bv; diff[s] += v; diff[s + r] -= v; }
      }
    }
    let acc = 0;
    for (let i = 0; i < len; i++) { acc += diff[i]; bw[i] = acc; }
    return W;
  }
  // Solve one line exactly: fix cells forced in every placement, refresh marginals.
  function solveLine(li) {
    const L = lines[li], W = tables(li);
    L.ways = W;
    if (W === 0) return 0;
    const { cells, len, row } = L;
    let free = 0;
    for (let i = 0; i < len; i++) {
      const p = cells[i];
      if (row) rowP[p] = bw[i] / W; else colP[p] = bw[i] / W;
      if (!grid[p]) {
        if (bw[i] === 0) setCell(p, WHITE);
        else if (bw[i] === W) setCell(p, BLACK);
        else free++;
      }
    }
    L.free = free;
    return 1;
  }
  function propagate() {
    while (checked < top || qh < q.length) {
      while (checked < top) {
        const p = trail[checked++];
        if (over) return -1;
        const lit = p * 2 + (grid[p] - 1);
        for (let a = arcHead[lit]; a; a = arcNext[a]) {
          work += 1;
          tot.left -= 1;
          if (work > limit || tot.left < 0) { over = true; return -1; }
          const t = arcTarget[a], qq = t >> 1, w = (t & 1) + 1;
          if (!grid[qq]) { curCause = -3 - p; setCell(qq, w); }
          else if (grid[qq] !== w) {
            conflictLine = -1; conflictA = p; conflictB = qq;
            jumpTarget = latestCause();
            return 0;
          }
        }
      }
      if (qh >= q.length) break;
      const li = q[qh++];
      pending[li] = 0;
      if (over) return -1;
      curCause = li;
      if (solveLine(li) === 0) {
        conflictLine = li;
        jumpTarget = latestCause();
        return 0;
      }
    }
    q.length = 0;
    qh = 0;
    return over ? -1 : 1;
  }
  // Combined row/column marginal for a cell, in (0,1) while the cell is unknown.
  // After refinement, the message-passing belief wins over the raw product.
  function combined(p) {
    if (hasBelief) {
      const x = msgR[p] + msgC[p];
      return 1 / (1 + Math.exp(-x));
    }
    const a = rowP[p], c = colP[p];
    if (a <= 0 || c <= 0) return 0;
    if (a >= 1 || c >= 1) return 1;
    const x = a * c, y = (1 - a) * (1 - c);
    return x / (x + y);
  }
  // Belief refinement: weighted line marginals by message passing. Each line's
  // placements are weighed by the other direction's messages, and the resulting
  // marginal updates this direction's message (damped, clamped). Reuses the
  // DP scratch arrays; call only at node boundaries, never mid-propagation.
  const msgR = new Float64Array(size), msgC = new Float64Array(size);
  const eb = new Float64Array(S), pref = new Float64Array(S + 1);
  let hasBelief = false, decisions = 0, nextRefine = 16;
  function wtables(li, isRow) {
    const L = lines[li], { runs, k, len, cells } = L, M = len + 1;
    for (let i = 0; i < len; i++) {
      wOk[i] = grid[cells[i]] !== BLACK ? 1 : 0;
      bOk[i] = grid[cells[i]] !== WHITE ? 1 : 0;
      const pr = isRow ? msgC[cells[i]] : msgR[cells[i]];
      eb[i] = Math.exp(pr < -4.5 ? -4.5 : pr > 4.5 ? 4.5 : pr);
    }
    wOk[len] = 1; bOk[len] = 0; wOk[M] = 0; bOk[M] = 0;
    eb[len] = 1; eb[M] = 1;
    badB[0] = 0;
    for (let i = 0; i <= M; i++) badB[i + 1] = badB[i] + (bOk[i] ? 0 : 1);
    pref[0] = 1;
    for (let i = 0; i <= M; i++) pref[i + 1] = pref[i] * eb[i];
    charge((k + 1) * S * 2);
    f.fill(0, 0, (k + 1) * S);
    b.fill(0, 0, (k + 1) * S);
    f[0] = 1;
    for (let i = 1; i <= M; i++) f[i] = wOk[i - 1] ? f[i - 1] : 0;
    for (let j = 1; j <= k; j++) {
      const r = runs[j - 1], off = j * S, poff = (j - 1) * S;
      for (let i = 1; i <= M; i++) {
        if (!wOk[i - 1]) { f[off + i] = 0; continue; }
        let v = f[off + i - 1];
        const s = i - 1 - r;
        if (s >= 0 && badB[i - 1] - badB[s] === 0) v += f[poff + s] * (pref[i - 1] / pref[s]);
        f[off + i] = v;
      }
    }
    b[k * S + M] = 1;
    for (let i = M - 1; i >= 0; i--) b[k * S + i] = wOk[i] ? b[k * S + i + 1] : 0;
    for (let j = k - 1; j >= 0; j--) {
      const r = runs[j], off = j * S, noff = (j + 1) * S;
      for (let i = M - 1; i >= 0; i--) {
        let v = wOk[i] ? b[off + i + 1] : 0;
        if (i + r <= len && badB[i + r] - badB[i] === 0 && wOk[i + r]) {
          v += b[noff + i + r + 1] * (pref[i + r] / pref[i]);
        }
        b[off + i] = v;
      }
    }
    const W = f[k * S + M];
    diff.fill(0, 0, M + 1);
    for (let j = 0; j < k; j++) {
      const r = runs[j], off = j * S, noff = (j + 1) * S;
      for (let s = L.minS[j]; s <= L.maxS[j]; s++) {
        if (badB[s + r] - badB[s] !== 0 || !wOk[s + r]) continue;
        const fv = f[off + s], bv = b[noff + s + r + 1];
        if (fv > 0 && bv > 0) { const v = fv * bv * (pref[s + r] / pref[s]); diff[s] += v; diff[s + r] -= v; }
      }
    }
    let acc = 0;
    for (let i = 0; i < len; i++) { acc += diff[i]; bw[i] = acc; }
    return W;
  }
  function refine(passes) {
    if (over) return;
    // Seed the messages once from the naive-Bayes marginals; later calls
    // keep the accumulated messages so a short refresh converges.
    if (!hasBelief) {
      for (let p = 0; p < size; p++) {
        if (grid[p]) { msgR[p] = 0; msgC[p] = 0; continue; }
        const pr = combined(p);
        const cl = Math.max(1e-9, Math.min(1 - 1e-9, pr));
        const l = Math.log(cl / (1 - cl));
        msgR[p] = l / 2;
        msgC[p] = l / 2;
      }
    }
    const damp = 0.55;
    // Sweep order depends on the variant (even = forward, 1 = reverse,
    // 2 = alternating): different orders converge to different beliefs,
    // so a later variant can succeed where an earlier one stalls.
    for (let pass = 0; pass < passes; pass++) {
      for (let id = 0; id < n; id++) {
        const li = variant % 4 === 2 ? (pass % 2 ? n - 1 - id : id)
          : variant % 4 === 1 ? n - 1 - id : id;
        const L = lines[li];
        if (!L.free) continue;
        const W = wtables(li, L.row);
        if (over || W <= 0) { if (over) return; continue; }
        const { cells, len, row } = L;
        for (let i = 0; i < len; i++) {
          const p = cells[i];
          if (grid[p]) continue;
          const m = Math.max(1e-9, Math.min(1 - 1e-9, bw[i] / W));
          const prior = row ? msgC[p] : msgR[p];
          let sig = Math.log(m / (1 - m)) - prior;
          if (sig > 4.5) sig = 4.5; else if (sig < -4.5) sig = -4.5;
          if (row) msgR[p] += damp * (sig - msgR[p]);
          else msgC[p] += damp * (sig - msgC[p]);
        }
      }
    }
    hasBelief = true;
  }
  // Try both values of a cell; keep what both trials agree on, or fix the cell
  // when one side contradicts. Returns {status, changed, gainB, gainW}:
  // 2 solved, 1 ok, 0 contradiction, -1 budget; gains count cells each trial fixed.
  function probe(p, learnFlag = false) {
    const mark = top;
    const saveJump = jumpTarget;
    curCause = -1;
    setCell(p, BLACK);
    let st = propagate();
    if (st === 1 && top === size) { jumpTarget = saveJump; return { status: 2 }; }
    let tag = 0, gainB = 0;
    if (st === 1) {
      gainB = top - mark - 1;
      if (learnFlag) learn(mark, p * 2 + 1);
      tag = ++stamp;
      for (let i = mark + 1; i < top; i++) {
        const q2 = trail[i];
        snap[q2] = tag;
        snapVal[q2] = grid[q2];
      }
    }
    undo(mark);
    jumpTarget = saveJump;
    if (st === -1) return { status: -1 };
    if (st === 0) {
      curCause = -1;
      setCell(p, WHITE);
      const s3 = propagate();
      return { status: s3 === 1 && top === size ? 2 : s3, changed: true };
    }
    curCause = -1;
    setCell(p, WHITE);
    const st2 = propagate();
    if (st2 === 1 && top === size) { jumpTarget = saveJump; return { status: 2 }; }
    if (st2 === -1) { undo(mark); jumpTarget = saveJump; return { status: -1 }; }
    const common = [];
    let gainW = 0;
    if (st2 === 1) {
      gainW = top - mark - 1;
      if (learnFlag) learn(mark, p * 2);
      for (let i = mark + 1; i < top; i++) {
        const q2 = trail[i];
        if (snap[q2] === tag && snapVal[q2] === grid[q2]) common.push(q2);
      }
    }
    undo(mark);
    jumpTarget = saveJump;
    if (st2 === 0) {
      curCause = -1;
      setCell(p, BLACK);
      const s3 = propagate();
      return { status: s3 === 1 && top === size ? 2 : s3, changed: true };
    }
    curCause = -1;
    for (const q2 of common) setCell(q2, snapVal[q2]);
    if (common.length) {
      const s4 = propagate();
      return { status: s4 === 1 && top === size ? 2 : s4, changed: true, gainB, gainW };
    }
    return { status: 1, changed: false, gainB, gainW };
  }
  // Unknown cells ordered by certainty (|p-0.5|), most certain first, top cap.
  // Candidate cells to probe: certainty, plus how tight the cell's lines are
  // (few placements per free cell) and how much the row/column marginals
  // disagree — those cells decide the most. A fixed hash breaks ties.
  function candidates(cap) {
    const list = [];
    for (let p = 0; p < size; p++) {
      if (grid[p]) continue;
      const pr = combined(p);
      const bias = Math.abs(pr - 0.5) * 2;
      const rl = lines[rowOf[p]], cl = lines[colOf[p]];
      const tightR = Math.log2(rl.ways + 1) / Math.max(1, rl.free);
      const tightC = Math.log2(cl.ways + 1) / Math.max(1, cl.free);
      const hard = 1 - Math.min(tightR, tightC);
      const conflict = Math.abs(rowP[p] - colP[p]);
      const jitter = ((Math.imul(p + 1, 0x9e3779b1) >>> 19) & 1023) / 1024;
      list.push({ p, pr, rank: 2.7 * bias + 1.4 * hard + 0.8 * conflict + 0.12 * jitter });
    }
    list.sort((a, b) => b.rank - a.rank || a.p - b.p);
    return list.slice(0, cap);
  }
  function rootProbe(maxCells, rounds) {
    for (let r = 0; r < rounds; r++) {
      if (over) return -1;
      const list = candidates(maxCells);
      let changed = false;
      for (let i = 0; i < list.length; i++) {
        const p = list[i].p;
        if (grid[p]) continue;
        const t = probe(p, r === 0);
        if (t.status === 2) return 2;
        if (t.status === -1) return -1;
        if (t.status === 0) return 0;
        if (t.changed) changed = true;
      }
      if (!changed) break;
    }
    return 1;
  }
  // All placements of a line consistent with the grid, best marginal first.
  function enumPlacements(li) {
    const L = lines[li];
    tables(li);
    if (over) return [];
    const { runs, k, len, cells } = L, out = [];
    function visit(j, i) {
      if (out.length >= 512) return;
      if (j === k) {
        for (let x = i; x < len; x++) if (!wOk[x]) return;
        pat.fill(WHITE, i, len);
        out.push(pat.slice());
        return;
      }
      const r = runs[j];
      for (let s = Math.max(i, L.minS[j]); s <= L.maxS[j]; s++) {
        if (wBad[s] - wBad[i] !== 0) continue;
        if (badB[s + r] - badB[s] !== 0 || !wOk[s + r]) continue;
        if (f[j * S + s] <= 0 || b[(j + 1) * S + s + r + 1] <= 0) continue;
        pat.fill(WHITE, i, s);
        pat.fill(BLACK, s, s + r);
        if (s + r < len) pat[s + r] = WHITE;
        visit(j + 1, s + r + 1);
        if (out.length >= 512) return;
      }
    }
    visit(0, 0);
    const scored = out.map((pl, idx) => {
      let sc = 0;
      for (let x = 0; x < len; x++) {
        const p = cells[x];
        if (grid[p]) continue;
        const pr = combined(p), q2 = pl[x] === BLACK ? pr : 1 - pr;
        sc += Math.log(q2 < 1e-12 ? 1e-12 : q2);
      }
      return { pl, sc, idx };
    });
    scored.sort((a, b) => (variant === 2 ? a.sc - b.sc : b.sc - a.sc) || a.idx - b.idx);
    return scored.map((o) => o.pl);
  }
  // Depth-first search with conflict backjumping: on a contradiction, a frame
  // whose branch is deeper than the conflict's level is skipped outright, and
  // a frame that exhausts its alternatives reports the parent's level.
  function search(depth) {
    while (true) {
      const st = propagate();
      if (st !== 1) return st;
      if (top === size) return 2;
      if (decisions >= nextRefine) {
        refine(4);
        nextRefine += 16;
        if (over) return -1;
      }
      const maxWays = variant === 1 ? 8 : 12;
      let best = -1, bestWays = Infinity, bestFree = -1;
      for (let li = 0; li < n; li++) {
        const L = lines[li];
        if (!L.free || L.ways < 2 || L.ways > maxWays) continue;
        if (L.ways < bestWays || (L.ways === bestWays && (variant === 4 ? L.free < bestFree : L.free > bestFree))) {
          best = li; bestWays = L.ways; bestFree = L.free;
        }
      }
      if (best >= 0) {
        const pls = enumPlacements(best);
        if (pls.length) {
          decisions++;
          const { cells, len } = lines[best];
          const frameMark = top;
          for (const pl of pls) {
            const mark = top;
            curCause = -1;
            for (let x = 0; x < len; x++) {
              const p = cells[x];
              if (!grid[p]) setCell(p, pl[x] === BLACK ? BLACK : WHITE);
            }
            const s = propagate();
            if (s === 2) return 2;
            if (s === -1) { undo(mark); return -1; }
            if (s === 0) {
              undo(mark);
              if (jumpTarget < mark) return 0;
              continue;
            }
            const r = search(depth + 1);
            if (r !== 0) { if (r === -1) undo(mark); return r; }
            undo(mark);
            if (jumpTarget < mark) return 0;
          }
          jumpTarget = frameMark - 1;
          return 0;
        }
      }
      // No tight line: probe the most certain cells and branch on the most
      // informative one. A probe that fixes anything restarts this node.
      const cap = size < 2800 ? 10 : 4;
      const list = candidates(cap);
      if (!list.length) return top === size ? 2 : 0;
      let bp = -1, bpr = 0.5, bestScore = -Infinity, progressed = false;
      for (const c of list) {
        if (grid[c.p]) continue;
        const t = probe(c.p);
        if (t.status === 2) return 2;
        if (t.status === -1) return -1;
        if (t.status === 0) return 0;
        if (t.changed) { progressed = true; break; }
        const gain = Math.sqrt((1 + t.gainB) * (1 + t.gainW));
        const sc = Math.log2(gain) + (variant ? 1.3 : 0.65) * c.rank;
        if (sc > bestScore) { bestScore = sc; bp = c.p; bpr = c.pr; }
      }
      if (progressed) continue;
      if (bp < 0) { bp = list[0].p; bpr = list[0].pr; }
      decisions++;
      const first = bpr >= 0.5 ? BLACK : WHITE;
      const frameMark = top;
      for (let t = 0; t < 2; t++) {
        const v = t === 0 ? first : first === BLACK ? WHITE : BLACK;
        const mark = top;
        curCause = -1;
        setCell(bp, v);
        const s = propagate();
        if (s === 2) return 2;
        if (s === -1) { undo(mark); return -1; }
        if (s === 0) {
          undo(mark);
          if (jumpTarget < mark) return 0;
          continue;
        }
        const r = search(depth + 1);
        if (r !== 0) { if (r === -1) undo(mark); return r; }
        undo(mark);
        if (jumpTarget < mark) return 0;
      }
      jumpTarget = frameMark - 1;
      return 0;
    }
  }
  return {
    grid, size, n,
    get top() { return top; },
    get work() { return work; },
    setVariant(v) { variant = v; },
    setLimit(l) { limit = l; },
    enqueueAll() { for (let id = 0; id < n; id++) enqueue(id); },
    // One attempt: propagate, probe, then search. Returns 2/1/0/-1.
    // Probing gets a share of the allowance; search keeps the rest.
    run() {
      msgR.fill(0); msgC.fill(0); hasBelief = false;
      decisions = 0; nextRefine = 16;
      const full = limit;
      limit = Math.max(4096, Math.floor(full * (size < 2800 ? 0.7 : 0.5)));
      let st = propagate();
      if (st === 1 && top < size) {
        st = rootProbe(size < 2800 ? Infinity : 1000, size < 2800 ? 8 : 2);
      }
      limit = full;
      if (work <= full && tot.left >= 0) over = false;
      if (st !== 0 && top < size) {
        refine(30);
        rootTop = top;
        st = search(0);
      }
      return st;
    },
    filled() {
      let c = 0;
      for (let p = 0; p < size; p++) if (grid[p]) c++;
      return c;
    },
  };
}

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const tot = { left: TOTAL };
const ids = readdirSync(IN).sort();
const jobs = [];
for (const id of ids) {
  const raw = readFileSync(`${IN}/${id}/puzzle.txt`, 'utf8').trimEnd().split(/\r?\n/);
  const [w, h] = raw[0].trim().split(/\s+/).map(Number);
  const clues = raw.slice(1, 1 + w + h).map((s) => {
    const a = s.trim().split(/\s+/).map(Number);
    return a[0] ? a : [];
  });
  const span = Math.max(w, h);
  const cap = span <= 30 ? 12000000 : span <= 50 ? 260000000 : 470000000;
  const first = span <= 30 ? cap : span <= 50 ? 130000000 : 206000000;
  jobs.push({ id, w, h, clues, cap, first, done: false, work: 0, best: null, bestFill: -1 });
}
function attempt(j, v, allowance) {
  const s = makeSolver(j.w, j.h, j.clues, tot);
  s.setVariant(v);
  s.setLimit(Math.min(allowance, tot.left));
  s.enqueueAll();
  const st = s.run();
  j.work += s.work;
  const fill = s.filled();
  if (fill > j.bestFill) { j.bestFill = fill; j.best = s.grid.slice(); }
  if (st === 2) j.done = true;
  return st;
}
for (const j of jobs) attempt(j, 0, j.first);
for (let round = 0; round < 5 && tot.left > 4096; round++) {
  const next = jobs.filter((j) => !j.done && j.cap - j.work > 4096);
  if (!next.length) break;
  const slice = Math.min(160000000, Math.floor(tot.left / next.length));
  if (slice <= 4096) break;
  for (const j of next) attempt(j, 1 + (round % 4), Math.min(j.cap - j.work, slice));
}
for (const j of jobs) {
  let out = '';
  for (let y = 0; y < j.h; y++) {
    for (let x = 0; x < j.w; x++) out += j.best[y * j.w + x] === BLACK ? '#' : '.';
    out += '\n';
  }
  mkdirSync(`${OUT}/${j.id}`, { recursive: true });
  writeFileSync(`${OUT}/${j.id}/solution.txt`, out, 'utf8');
}
