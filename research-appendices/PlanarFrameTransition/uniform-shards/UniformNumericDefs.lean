import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Sqrt

namespace FrameUniformCertificate

structure Box where
  sl : ℚ
  sh : ℚ
  zl : ℚ
  zh : ℚ
  rl : ℚ
  rh : ℚ
  ml : ℚ
  mh : ℚ

def grid : Nat := 8192
def Nmin : ℚ := 101
def gainScale : ℚ := 16 / 25
def logLower : ℚ := 693 / 1000
def margin : ℚ := 1 / 10000

def sqrtLower (x : ℚ) : ℚ :=
  let k := Nat.sqrt ((x.num.natAbs * grid ^ 2) / x.den)
  (k : ℚ) / grid

def sqrtUpper (x : ℚ) : ℚ :=
  let l := sqrtLower x
  if l ^ 2 = x then l else l + 1 / grid

def clip (b : Box) : Box :=
  let sl := max b.sl b.zl
  let zh := min b.zh b.sh
  let mh := min b.mh (17 / 10)
  let tl := b.rl * (2 - b.rl)
  let g := max 0 (max (b.zl + b.rl - 1) (1 - zh - b.rh))
  let ml := max b.ml (max (2 / 25)
    (max (1 - b.sh ^ 2) (max ((2 - b.rh) * (1 - zh)) (tl + g * (2 - g)))))
  { b with sl, zh, ml, mh }

def infeasible (b : Box) : Bool :=
  decide (b.sh < b.zl ∨ (clip b).mh < (clip b).ml)

def lowerEnergy (b : Box) : ℚ :=
  let tl := b.rl * (2 - b.rl)
  let th := b.rh * (2 - b.rh)
  let ul := max 0 (b.ml - th)
  let uh := max 0 (b.mh - tl)
  let b₀ := 2 * b.ml * (1 - b.mh / Nmin)
  let J := max 0 (max ((1 - th) * b.ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let b₁ := max 0 (max ((1 - 2 * b.mh) * b₀) (2 * (1 - 4 * b.mh / Nmin) * J))
  let br := max 0 (b₀ - 2 * (b.mh / Nmin + th))
  let f := max 0 (1 - 2 * uh)
  gainScale * (logLower * b₀ + (193 / 1000) * max b₁ (br * f) +
    (109 / 1000) * br * f ^ 2 + (76 / 1000) * br * f ^ 3 -
    (182 / 1000) * b.sh ^ 2 / Nmin)

def energyTest (unclipped : Box) : Bool :=
  let b := clip unclipped
  decide (1 - b.sl ^ 2 ≤ lowerEnergy b)

def tLower (b : Box) : ℚ := b.rl * (2 - b.rl)

def tUpper (b : Box) : ℚ := b.rh * (2 - b.rh)

def upperU (b : Box) : ℚ := max 0 (b.mh - tLower b)

def upperRho (b : Box) : ℚ :=
  min b.sh ((1 - b.rl) * b.zh +
    sqrtUpper (tUpper b) * sqrtUpper (max 0 (b.sh ^ 2 - b.zl ^ 2)))

def lowerRow (b : Box) : ℚ :=
  gainScale * (logLower * (1 - 1 / Nmin) - (1 - tLower b + b.mh / Nmin))

def upperDisplacement (b : Box) : ℚ :=
  upperU b / (1 + sqrtLower (1 - upperU b))

def upperLoss (b : Box) : ℚ :=
  upperRho b - b.sl ^ 2 +
    max 0 (1 + b.sl ^ 2 - 2 * upperRho b) / (Nmin - 1) + upperDisplacement b

def removalTest (unclipped : Box) : Bool :=
  let b := clip unclipped
  decide (upperU b < 1 ∧ b.zh + 1 - b.rl + upperU b < 2 ∧
    lowerRow b ≥ upperLoss b + margin)

inductive Certificate where
  | empty
  | energy
  | removal
  | splitS (x : ℚ) (left right : Certificate)
  | splitZ (x : ℚ) (left right : Certificate)
  | splitR (x : ℚ) (left right : Certificate)
  | splitM (x : ℚ) (left right : Certificate)

def check (b : Box) : Certificate → Bool
  | .empty => infeasible b
  | .energy => energyTest b
  | .removal => removalTest b
  | .splitS x left right =>
      check { b with sh := min b.sh x } left && check { b with sl := max b.sl x } right
  | .splitZ x left right =>
      check { b with zh := min b.zh x } left && check { b with zl := max b.zl x } right
  | .splitR x left right =>
      check { b with rh := min b.rh x } left && check { b with rl := max b.rl x } right
  | .splitM x left right =>
      check { b with mh := min b.mh x } left && check { b with ml := max b.ml x } right

def rootBox : Box := ⟨0, 1, 0, 1, 0, 1, 0, 2⟩

end FrameUniformCertificate
