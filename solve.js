// A faster drop-in for makefun-diff 1.0.0: run(input) returns exactly makefun-diff's patch of
// input { old, new }, byte for byte, by the same rule (line tokenize on "\n" only, common prefix/suffix
// trimmed, then Myers's greedy furthest-reaching search with the deletion winning ties, no edge pruning,
// snakes followed to their end; the patch with 3 lines of context, hunks merged across gaps of at most 6
// kept lines, deletions before insertions in each change run, "%" after a line that ends its text with no
// newline). The speed comes from the mechanics, not the rule: lines are mapped to integer ids once, the
// search runs on Int32Arrays with no per-step object allocation, and the winning path is rebuilt by
// walking the stored per-depth furthest-reach layers backwards, re-applying the same candidate rule.

const KEEP = '=';
const DELETE = '-';
const INSERT = '+';
const CONTEXT = 3;
/** Sentinel for "no path reaches this diagonal at this depth" (a real furthest reach is always >= -1). */
const UNDEF = -2;

/** A text's lines (each with its "\n"; the last without, when the text does not end in one), as integer ids. */
function tokenize(text, map, lines) {
  const ids = [];
  const len = text.length;
  let start = 0;
  while (start < len) {
    const idx = text.indexOf('\n', start);
    let line;
    if (idx === -1) {
      line = text.slice(start);
      start = len;
    } else {
      line = text.slice(start, idx + 1);
      start = idx + 1;
    }
    lines.push(line);
    const id = map.get(line);
    if (id === undefined) {
      const fresh = map.size;
      map.set(line, fresh);
      ids.push(fresh);
    } else {
      ids.push(id);
    }
  }
  return Int32Array.from(ids);
}

/**
 * The edit runs of A into B (the middle left after prefix/suffix trimming), appended to `runs` as
 * { kind, count } with adjacent same-kind runs merged (the patch reads merged runs the same way).
 * Replicates the reference search step for step.
 */
function middleRuns(A, B, runs) {
  const oldLen = A.length;
  const newLen = B.length;
  let x = -1;
  let y = -1;
  while (x + 1 < oldLen && y + 1 < newLen && A[x + 1] === B[y + 1]) { x++; y++; }
  const layers = [];
  const v0 = new Int32Array(1);
  v0[0] = x;
  layers.push(v0);
  let foundD = 0;
  let foundK = 0;
  if (!(x + 1 >= oldLen && y + 1 >= newLen)) {
    let done = false;
    for (let d = 1; d <= oldLen + newLen && !done; d++) {
      const prev = layers[d - 1];
      const cur = new Int32Array(2 * d + 1).fill(UNDEF);
      layers.push(cur);
      for (let k = -d; k <= d; k += 2) {
        const remV = k > -d ? prev[k + d - 2] : UNDEF;
        const addV = k < d ? prev[k + d] : UNDEF;
        const canRemove = remV !== UNDEF && remV + 1 < oldLen;
        const canAdd = addV !== UNDEF && addV - k < newLen;
        if (!canRemove && !canAdd) continue;
        let nx = (canRemove ? remV + 1 : -2) >= (canAdd ? addV : -2) ? remV + 1 : addV;
        let ny = nx - k;
        while (nx + 1 < oldLen && ny + 1 < newLen && A[nx + 1] === B[ny + 1]) { nx++; ny++; }
        cur[k + d] = nx;
        if (nx + 1 >= oldLen && ny + 1 >= newLen) { foundD = d; foundK = k; done = true; break; }
      }
    }
    if (!done) throw new Error('makefun-diff: the search ended without reaching both ends');
  }
  const stepKind = [];
  const stepSnake = [];
  let X = layers[foundD][foundK + foundD] + 1;
  let k = foundK;
  for (let d = foundD; d >= 1; d--) {
    const prev = layers[d - 1];
    const remV = k > -d ? prev[k + d - 2] : UNDEF;
    const addV = k < d ? prev[k + d] : UNDEF;
    const canRemove = remV !== UNDEF && remV + 1 < oldLen;
    const canAdd = addV !== UNDEF && addV - k < newLen;
    if ((canRemove ? remV + 1 : -2) >= (canAdd ? addV : -2)) {
      const predX = remV + 1;
      stepKind.push(DELETE);
      stepSnake.push(X - 1 - predX);
      X = predX;
      k -= 1;
    } else {
      const predX = addV + 1;
      stepKind.push(INSERT);
      stepSnake.push(X - predX);
      X = predX;
      k += 1;
    }
  }
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  };
  pushRun(KEEP, X);
  for (let i = stepKind.length - 1; i >= 0; i--) {
    pushRun(stepKind[i], 1);
    pushRun(KEEP, stepSnake[i]);
  }
}

/** makefun-diff 1.0.0's answer for one case's input: its patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aText = input.old;
  const bText = input.new;
  const map = new Map();
  const aLines = [];
  const bLines = [];
  const aIds = tokenize(aText, map, aLines);
  const bIds = tokenize(bText, map, bLines);
  const n = aIds.length;
  const m = bIds.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  middleRuns(aIds.subarray(prefix, n - suffix), bIds.subarray(prefix, m - suffix), runs);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  // Only a text's last line can lack its "\n"; it is written with one and followed by a "%" line.
  const aTail = n > 0 && !aText.endsWith('\n') ? '\n%\n' : '';
  const bTail = m > 0 && !bText.endsWith('\n') ? '\n%\n' : '';
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(KEEP + aLines[at] + (at === n - 1 ? aTail : ''));
      for (let i = 0; i < c.dels; i++) {
        const idx = c.o + i;
        out.push(DELETE + aLines[idx] + (idx === n - 1 ? aTail : ''));
      }
      for (let i = 0; i < c.ins; i++) {
        const idx = c.p + i;
        out.push(INSERT + bLines[idx] + (idx === m - 1 ? bTail : ''));
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(KEEP + aLines[at] + (at === n - 1 ? aTail : ''));
  }
  return out.join('');
}
