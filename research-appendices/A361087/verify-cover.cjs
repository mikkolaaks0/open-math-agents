// Independent checker for sorted cube normals. Run with Node.js and no dependencies.
'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

function read(name) {
  return JSON.parse(fs.readFileSync(path.join(__dirname, name), 'utf8'));
}

function dot(vertex, normal) {
  return normal.reduce((sum, value, j) => sum + ((vertex >> j) & 1 ? value : -value), 0);
}

function determinant(matrix) {
  if (matrix.length === 0) return 1n;
  return matrix[0].reduce((sum, a, j) => {
    if (a === 0n) return sum;
    const minor = matrix.slice(1).map(row => row.filter((_, k) => k !== j));
    return sum + (j % 2 ? -a : a) * determinant(minor);
  }, 0n);
}

function verify(n, bound, maximum, example) {
  // An integer q from a reduced determinant has (q * 2^(n-1))^2 <= n^n.
  const scale = 2n ** BigInt(n - 1);
  assert(((BigInt(bound) + 1n) * scale) ** 2n > BigInt(n) ** BigInt(n));
  const all = Array.from({length: 2 ** n}, (_, i) => i);
  const bits = all.map(i => 1n << BigInt(i));
  const cover = read('a361087-witness' + n + '.json').cover.map(([v]) => {
    assert.equal(v.length, n);
    assert(v.every(Number.isSafeInteger) && v.some(x => x !== 0));
    return all.reduce((mask, r) => dot(r, v) === 0 ? mask | bits[r] : mask, 0n);
  });
  let normals = 0, levels = 0;
  function visit(w, min) {
    if (w.length < n) {
      for (let x = min; x <= bound; x++) visit([...w, x], x);
      return;
    }
    normals++;
    const norm = w.reduce((s, x) => s + x * x, 0);
    const l1 = w.reduce((s, x) => s + x, 0);
    const sections = [];
    for (let c = 1; maximum*c*c < norm; c++) {
      if (c % 2 === l1 % 2) sections[c] = 0n;
    }
    if (sections.length === 0) return;
    for (const r of all) {
      const c = dot(r, w);
      if (sections[c] !== undefined) sections[c] |= bits[r];
    }
    for (const section of sections) {
      if (section === undefined) continue;
      levels++;
      assert(cover.some(mask => (section & mask) === section), 'missing obstruction: ' + w);
    }
  }
  visit([], 0);

  // Certify attainability directly from the rows and the equation M w = 1.
  const rows = example.independentRowMasks;
  assert.equal(rows.length, n);
  assert.equal(example.normal.length, n);
  assert(rows.every(r => Number.isInteger(r) && r >= 0 && r < all.length && dot(r, example.normal) === 1));
  const A = rows.map(r => Array.from({length:n}, (_, j) => ((r >> j) & 1) ? 1n : -1n));
  const det = determinant(A);
  assert.notEqual(det, 0n);
  assert.equal(example.normal.reduce((s, x) => s + x*x, 0), maximum);
  console.log('n=' + n + ' maximum=' + maximum + ' sorted normals=' + normals +
    ' strict compatible levels=' + levels + ' obstruction vectors=' + cover.length + ' witness det=' + det);
}

const examples = read('a361087-result.json');
verify(6, 6, 59, examples[0].equalities[0]);
verify(7, 14, 203, examples[1].equalities[0]);

const eight = [2,5,6,8,11,14,15,18];
const masks = [59,92,102,112,150,165,168,195];
const matrix = masks.map(r => eight.map((_, j) => ((r >> j)&1) ? 1n : -1n));
const det = determinant(matrix);
assert.notEqual(det, 0n);
assert(masks.every(r => dot(r, eight) === 1));
assert.equal(eight.reduce((s, x) => s + x*x, 0), 995);
console.log('n=8 explicit lower bound=995 witness det=' + det);
