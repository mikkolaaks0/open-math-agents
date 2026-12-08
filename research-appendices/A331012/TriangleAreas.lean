import OMAStatements.S_oeis_a331012

namespace TriangleRecords

def limit : ℕ := 372556800

def gapArea (x u v : ℕ) : ℕ :=
  x * (x + 2*u) * (x + 2*u + 2*v) * (3*x + 4*u + 2*v)

def vCount (x u : ℕ) : ℕ :=
  ((limit / (x*(x+2*u))).sqrt - (x+2*u))/2 + 1

def areas : List ℕ :=
  (List.range 110).flatMap fun i => (List.range 300).flatMap fun u =>
    (List.range (vCount (i+1) u)).map fun v => gapArea (i+1) u v

end TriangleRecords
