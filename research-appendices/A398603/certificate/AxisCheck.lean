import Init

namespace AxisCertificate

def bad (q z : Nat) : Bool := z % q == 0 && z % (q*q) != 0

def leftBound (s d q j prev : Nat) : Nat :=
  if j < prev && (s < j*d || bad q (s-j*d)) then j else prev

def rightBound (s d q j prev : Nat) : Nat :=
  if j < prev && bad q (s+j*d) then j else prev

def bounds (s d q inv lb rb : Nat) : Nat × Nat :=
  let r := s * ((inv >>> (9*(d%q))) % 512) % q
  let l := if r = 0 then q else r
  let u := q - r
  let lb' := leftBound s d q l lb
  let rb' := rightBound s d q u rb
  (leftBound s d q (l+q) lb', rightBound s d q (u+q) rb')

def checkPair (s d : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (q,inv) :: qs, lb, rb =>
      let b := bounds s d q inv lb rb
      b.1+b.2 ≤ 31 || checkPair s d qs b.1 b.2

def primitive (t : Nat) : Bool :=
  t%2 != 0 && t%3 != 0 && t%7 != 0 && t%11 != 0

def pythagorean (t w : Nat) : Bool :=
  let x := w % 8192
  let y := w / 8192
  x != 0 && y != 0 && x*x+y*y == t*t

def checkRow (t w : Nat) (qs : List (Nat × Nat)) : Bool :=
  !primitive t || pythagorean t w ||
    (List.range 1202).all (fun k => checkPair (t*t) (924*(k+1)) qs 34 34)

end AxisCertificate
