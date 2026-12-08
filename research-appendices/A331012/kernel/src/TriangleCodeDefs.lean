import TriangleCutoff

namespace TriangleRecords

def codeArea (c : ℕ) : ℕ :=
  gapArea (c % 110 + 1) ((c / 110) % 300) (c / (110 * 300))

def totalCount : ℕ :=
  ((List.range 110).map fun i =>
    ((List.range 300).map fun u => countTo limit (i+1) u).sum).sum

end TriangleRecords
