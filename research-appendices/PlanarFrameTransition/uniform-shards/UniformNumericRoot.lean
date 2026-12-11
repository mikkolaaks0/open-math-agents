import UniformNumericPart00
import UniformNumericPart01
import UniformNumericPart02
import UniformNumericPart03
import UniformNumericPart04
import UniformNumericPart05
import UniformNumericPart06
import UniformNumericPart07
import UniformNumericPart08
import UniformNumericPart09
import UniformNumericPart10
import UniformNumericPart11
import UniformNumericPart12
import UniformNumericPart13
import UniformNumericPart14
import UniformNumericPart15
import UniformNumericPart16
import UniformNumericPart17
import UniformNumericPart18
import UniformNumericPart19
import UniformNumericPart20
import UniformNumericPart21
import UniformNumericPart22
import UniformNumericPart23
import UniformNumericPart24
import UniformNumericPart25
import UniformNumericPart26
import UniformNumericPart27
import UniformNumericPart28
import UniformNumericPart29

namespace FrameUniformCertificate

deriving instance DecidableEq for Box

private theorem checked_at {actual documented : Box} {certificate : Certificate}
    (h : check documented certificate = true) (e : actual = documented) :
    check actual certificate = true := by
  cases e
  exact h

private theorem checked_splitS (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with sh := min b.sh x } left = true)
    (hr : check { b with sl := max b.sl x } right = true) :
    check b (.splitS x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitZ (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with zh := min b.zh x } left = true)
    (hr : check { b with zl := max b.zl x } right = true) :
    check b (.splitZ x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitR (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with rh := min b.rh x } left = true)
    (hr : check { b with rl := max b.rl x } right = true) :
    check b (.splitR x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitM (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with mh := min b.mh x } left = true)
    (hr : check { b with ml := max b.ml x } right = true) :
    check b (.splitM x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private def join000 : Certificate := .splitM (6656 / 8192) subtree011 subtree012

private theorem join000_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join000 = true := by
  exact checked_splitM ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (6656 / 8192) subtree011 subtree012
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 6656 / 8192⟩) subtree011_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6656 / 8192, 7168 / 8192⟩) subtree012_valid (by decide +kernel))

private def join001 : Certificate := .splitR (3584 / 8192) subtree010 join000

private theorem join001_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join001 = true := by
  exact checked_splitR ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree010 join000
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree010_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join000_valid (by decide +kernel))

private def join002 : Certificate := .splitZ (3584 / 8192) subtree009 join001

private theorem join002_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join002 = true := by
  exact checked_splitZ ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree009 join001
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree009_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join001_valid (by decide +kernel))

private def join003 : Certificate := .splitS (3584 / 8192) subtree008 join002

private theorem join003_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join003 = true := by
  exact checked_splitS ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree008 join002
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree008_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join002_valid (by decide +kernel))

private def join004 : Certificate := .splitM (7168 / 8192) join003 subtree013

private theorem join004_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join004 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join003 subtree013
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join003_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree013_valid (by decide +kernel))

private def join005 : Certificate := .splitR (3072 / 8192) subtree007 join004

private theorem join005_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join005 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree007 join004
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree007_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join004_valid (by decide +kernel))

private def join006 : Certificate := .splitZ (3072 / 8192) subtree006 join005

private theorem join006_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join006 = true := by
  exact checked_splitZ ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree006 join005
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree006_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join005_valid (by decide +kernel))

private def join007 : Certificate := .splitS (3072 / 8192) subtree005 join006

private theorem join007_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join007 = true := by
  exact checked_splitS ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree005 join006
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree005_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join006_valid (by decide +kernel))

private def join008 : Certificate := .splitM (6144 / 8192) subtree004 join007

private theorem join008_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join008 = true := by
  exact checked_splitM ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree004 join007
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree004_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join007_valid (by decide +kernel))

private def join009 : Certificate := .splitR (2048 / 8192) subtree003 join008

private theorem join009_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join009 = true := by
  exact checked_splitR ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree003 join008
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree003_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join008_valid (by decide +kernel))

private def join010 : Certificate := .splitZ (2048 / 8192) subtree002 join009

private theorem join010_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join010 = true := by
  exact checked_splitZ ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree002 join009
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree002_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join009_valid (by decide +kernel))

private def join011 : Certificate := .splitS (2048 / 8192) subtree001 join010

private theorem join011_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join011 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree001 join010
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree001_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join010_valid (by decide +kernel))

private def join012 : Certificate := .splitM (4096 / 8192) subtree000 join011

private theorem join012_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ join012 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree000 join011
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree000_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join011_valid (by decide +kernel))

private def join013 : Certificate := .splitS (2560 / 8192) subtree019 subtree020

private theorem join013_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ join013 = true := by
  exact checked_splitS ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ (2560 / 8192) subtree019 subtree020
    (checked_at (documented := ⟨2048 / 8192, 2560 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree019_valid (by decide +kernel))
    (checked_at (documented := ⟨2560 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree020_valid (by decide +kernel))

private def join014 : Certificate := .splitM (7168 / 8192) subtree018 join013

private theorem join014_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join014 = true := by
  exact checked_splitM ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) subtree018 join013
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree018_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) join013_valid (by decide +kernel))

private def join015 : Certificate := .splitR (5120 / 8192) join014 subtree021

private theorem join015_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join015 = true := by
  exact checked_splitR ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join014 subtree021
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join014_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree021_valid (by decide +kernel))

private def join016 : Certificate := .splitZ (3072 / 8192) join015 subtree022

private theorem join016_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join016 = true := by
  exact checked_splitZ ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) join015 subtree022
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join015_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree022_valid (by decide +kernel))

private def join017 : Certificate := .splitM (7168 / 8192) subtree023 subtree024

private theorem join017_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join017 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) subtree023 subtree024
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree023_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree024_valid (by decide +kernel))

private def join018 : Certificate := .splitR (5120 / 8192) join017 subtree025

private theorem join018_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join018 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join017 subtree025
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join017_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree025_valid (by decide +kernel))

private def join019 : Certificate := .splitZ (3584 / 8192) subtree027 subtree028

private theorem join019_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join019 = true := by
  exact checked_splitZ ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree027 subtree028
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree027_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree028_valid (by decide +kernel))

private def join020 : Certificate := .splitS (3584 / 8192) subtree026 join019

private theorem join020_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join020 = true := by
  exact checked_splitS ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree026 join019
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree026_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join019_valid (by decide +kernel))

private def join021 : Certificate := .splitS (3584 / 8192) subtree029 subtree030

private theorem join021_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ join021 = true := by
  exact checked_splitS ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ (3584 / 8192) subtree029 subtree030
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree029_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree030_valid (by decide +kernel))

private def join022 : Certificate := .splitM (7168 / 8192) join020 join021

private theorem join022_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join022 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join020 join021
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join020_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) join021_valid (by decide +kernel))

private def join023 : Certificate := .splitR (5120 / 8192) join022 subtree031

private theorem join023_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join023 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join022 subtree031
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join022_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree031_valid (by decide +kernel))

private def join024 : Certificate := .splitZ (3072 / 8192) join018 join023

private theorem join024_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join024 = true := by
  exact checked_splitZ ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) join018 join023
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join018_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join023_valid (by decide +kernel))

private def join025 : Certificate := .splitS (3072 / 8192) join016 join024

private theorem join025_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join025 = true := by
  exact checked_splitS ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) join016 join024
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join016_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join024_valid (by decide +kernel))

private def join026 : Certificate := .splitM (6144 / 8192) subtree017 join025

private theorem join026_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ join026 = true := by
  exact checked_splitM ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree017 join025
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree017_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join025_valid (by decide +kernel))

private def join027 : Certificate := .splitR (6144 / 8192) join026 subtree032

private theorem join027_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join027 = true := by
  exact checked_splitR ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join026 subtree032
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩) join026_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree032_valid (by decide +kernel))

private def join028 : Certificate := .splitZ (2048 / 8192) subtree016 join027

private theorem join028_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join028 = true := by
  exact checked_splitZ ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree016 join027
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree016_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join027_valid (by decide +kernel))

private def join029 : Certificate := .splitS (2048 / 8192) subtree015 join028

private theorem join029_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join029 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree015 join028
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree015_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join028_valid (by decide +kernel))

private def join030 : Certificate := .splitM (4096 / 8192) subtree014 join029

private theorem join030_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join030 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree014 join029
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩) subtree014_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join029_valid (by decide +kernel))

private def join031 : Certificate := .splitR (4096 / 8192) join012 join030

private theorem join031_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join031 = true := by
  exact checked_splitR ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join012 join030
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩) join012_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join030_valid (by decide +kernel))

private def join032 : Certificate := .splitZ (4096 / 8192) join031 subtree033

private theorem join032_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join032 = true := by
  exact checked_splitZ ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join031 subtree033
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join031_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) subtree033_valid (by decide +kernel))

private def join033 : Certificate := .splitS (5120 / 8192) subtree038 subtree039

private theorem join033_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join033 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) subtree038 subtree039
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree038_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree039_valid (by decide +kernel))

private def join034 : Certificate := .splitM (6144 / 8192) subtree037 join033

private theorem join034_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join034 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree037 join033
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree037_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join033_valid (by decide +kernel))

private def join035 : Certificate := .splitR (2048 / 8192) subtree036 join034

private theorem join035_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join035 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree036 join034
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree036_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join034_valid (by decide +kernel))

private def join036 : Certificate := .splitZ (2048 / 8192) subtree035 join035

private theorem join036_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join036 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree035 join035
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree035_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join035_valid (by decide +kernel))

private def join037 : Certificate := .splitS (6144 / 8192) join036 subtree040

private theorem join037_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join037 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join036 subtree040
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join036_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree040_valid (by decide +kernel))

private def join038 : Certificate := .splitM (4096 / 8192) subtree034 join037

private theorem join038_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ join038 = true := by
  exact checked_splitM ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree034 join037
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree034_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join037_valid (by decide +kernel))

private def join039 : Certificate := .splitZ (3584 / 8192) subtree045 subtree046

private theorem join039_valid : check ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join039 = true := by
  exact checked_splitZ ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree045 subtree046
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree045_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree046_valid (by decide +kernel))

private def join040 : Certificate := .splitS (4608 / 8192) join039 subtree047

private theorem join040_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join040 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (4608 / 8192) join039 subtree047
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join039_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree047_valid (by decide +kernel))

private def join041 : Certificate := .splitM (7168 / 8192) join040 subtree048

private theorem join041_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join041 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join040 subtree048
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join040_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree048_valid (by decide +kernel))

private def join042 : Certificate := .splitR (5120 / 8192) join041 subtree049

private theorem join042_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join042 = true := by
  exact checked_splitR ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join041 subtree049
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join041_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree049_valid (by decide +kernel))

private def join043 : Certificate := .splitZ (3072 / 8192) subtree044 join042

private theorem join043_valid : check ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join043 = true := by
  exact checked_splitZ ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree044 join042
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree044_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join042_valid (by decide +kernel))

private def join044 : Certificate := .splitS (5120 / 8192) join043 subtree050

private theorem join044_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join044 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join043 subtree050
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join043_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree050_valid (by decide +kernel))

private def join045 : Certificate := .splitM (6144 / 8192) subtree043 join044

private theorem join045_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ join045 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree043 join044
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree043_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join044_valid (by decide +kernel))

private def join046 : Certificate := .splitR (6144 / 8192) join045 subtree051

private theorem join046_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join046 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join045 subtree051
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩) join045_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree051_valid (by decide +kernel))

private def join047 : Certificate := .splitZ (2048 / 8192) subtree042 join046

private theorem join047_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join047 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree042 join046
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree042_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join046_valid (by decide +kernel))

private def join048 : Certificate := .splitS (6144 / 8192) join047 subtree052

private theorem join048_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join048 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join047 subtree052
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join047_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree052_valid (by decide +kernel))

private def join049 : Certificate := .splitM (4096 / 8192) subtree041 join048

private theorem join049_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join049 = true := by
  exact checked_splitM ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree041 join048
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩) subtree041_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join048_valid (by decide +kernel))

private def join050 : Certificate := .splitR (4096 / 8192) join038 join049

private theorem join050_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join050 = true := by
  exact checked_splitR ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join038 join049
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩) join038_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join049_valid (by decide +kernel))

private def join051 : Certificate := .splitR (1792 / 8192) subtree064 subtree065

private theorem join051_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ join051 = true := by
  exact checked_splitR ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ (1792 / 8192) subtree064 subtree065
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 1792 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree064_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1792 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree065_valid (by decide +kernel))

private def join052 : Certificate := .splitZ (5888 / 8192) subtree063 join051

private theorem join052_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ join052 = true := by
  exact checked_splitZ ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) subtree063 join051
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 5888 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree063_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) join051_valid (by decide +kernel))

private def join053 : Certificate := .splitS (5888 / 8192) subtree062 join052

private theorem join053_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ join053 = true := by
  exact checked_splitS ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) subtree062 join052
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree062_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) join052_valid (by decide +kernel))

private def join054 : Certificate := .splitM (3584 / 8192) subtree061 join053

private theorem join054_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join054 = true := by
  exact checked_splitM ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (3584 / 8192) subtree061 join053
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree061_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) join053_valid (by decide +kernel))

private def join055 : Certificate := .splitR (1536 / 8192) subtree060 join054

private theorem join055_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join055 = true := by
  exact checked_splitR ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (1536 / 8192) subtree060 join054
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 1536 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree060_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join054_valid (by decide +kernel))

private def join056 : Certificate := .splitZ (5632 / 8192) subtree059 join055

private theorem join056_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join056 = true := by
  exact checked_splitZ ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (5632 / 8192) subtree059 join055
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree059_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join055_valid (by decide +kernel))

private def join057 : Certificate := .splitS (5632 / 8192) subtree058 join056

private theorem join057_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join057 = true := by
  exact checked_splitS ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (5632 / 8192) subtree058 join056
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree058_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join056_valid (by decide +kernel))

private def join058 : Certificate := .splitM (3072 / 8192) subtree057 join057

private theorem join058_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join058 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) subtree057 join057
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree057_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join057_valid (by decide +kernel))

private def join059 : Certificate := .splitR (1024 / 8192) subtree056 join058

private theorem join059_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join059 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (1024 / 8192) subtree056 join058
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree056_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join058_valid (by decide +kernel))

private def join060 : Certificate := .splitZ (5120 / 8192) subtree055 join059

private theorem join060_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join060 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (5120 / 8192) subtree055 join059
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree055_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join059_valid (by decide +kernel))

private def join061 : Certificate := .splitS (5120 / 8192) subtree054 join060

private theorem join061_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join061 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (5120 / 8192) subtree054 join060
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree054_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join060_valid (by decide +kernel))

private def join062 : Certificate := .splitM (2048 / 8192) subtree053 join061

private theorem join062_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ join062 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) subtree053 join061
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree053_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join061_valid (by decide +kernel))

private def join063 : Certificate := .splitR (2304 / 8192) subtree073 subtree074

private theorem join063_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join063 = true := by
  exact checked_splitR ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (2304 / 8192) subtree073 subtree074
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree073_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree074_valid (by decide +kernel))

private def join064 : Certificate := .splitZ (5888 / 8192) join063 subtree075

private theorem join064_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join064 = true := by
  exact checked_splitZ ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) join063 subtree075
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join063_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree075_valid (by decide +kernel))

private def join065 : Certificate := .splitS (6016 / 8192) subtree077 subtree078

private theorem join065_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩ join065 = true := by
  exact checked_splitS ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩ (6016 / 8192) subtree077 subtree078
    (checked_at (documented := ⟨5888 / 8192, 6016 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩) subtree077_valid (by decide +kernel))
    (checked_at (documented := ⟨6016 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩) subtree078_valid (by decide +kernel))

private def join066 : Certificate := .splitM (3840 / 8192) join065 subtree079

private theorem join066_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩ join066 = true := by
  exact checked_splitM ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩ (3840 / 8192) join065 subtree079
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩) join065_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3840 / 8192, 4096 / 8192⟩) subtree079_valid (by decide +kernel))

private def join067 : Certificate := .splitR (2304 / 8192) join066 subtree080

private theorem join067_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join067 = true := by
  exact checked_splitR ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (2304 / 8192) join066 subtree080
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩) join066_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2304 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree080_valid (by decide +kernel))

private def join068 : Certificate := .splitZ (5888 / 8192) subtree076 join067

private theorem join068_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join068 = true := by
  exact checked_splitZ ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) subtree076 join067
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree076_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join067_valid (by decide +kernel))

private def join069 : Certificate := .splitS (5888 / 8192) join064 join068

private theorem join069_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join069 = true := by
  exact checked_splitS ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) join064 join068
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join064_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join068_valid (by decide +kernel))

private def join070 : Certificate := .splitM (3584 / 8192) subtree072 join069

private theorem join070_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192⟩ join070 = true := by
  exact checked_splitM ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192⟩ (3584 / 8192) subtree072 join069
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree072_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join069_valid (by decide +kernel))

private def join071 : Certificate := .splitR (2560 / 8192) join070 subtree081

private theorem join071_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ join071 = true := by
  exact checked_splitR ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ (2560 / 8192) join070 subtree081
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192⟩) join070_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2560 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree081_valid (by decide +kernel))

private def join072 : Certificate := .splitZ (5632 / 8192) subtree071 join071

private theorem join072_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ join072 = true := by
  exact checked_splitZ ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ (5632 / 8192) subtree071 join071
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree071_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) join071_valid (by decide +kernel))

private def join073 : Certificate := .splitS (5632 / 8192) subtree070 join072

private theorem join073_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ join073 = true := by
  exact checked_splitS ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ (5632 / 8192) subtree070 join072
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree070_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) join072_valid (by decide +kernel))

private def join074 : Certificate := .splitM (3072 / 8192) subtree069 join073

private theorem join074_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192⟩ join074 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) subtree069 join073
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree069_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) join073_valid (by decide +kernel))

private def join075 : Certificate := .splitR (3072 / 8192) join074 subtree082

private theorem join075_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ join075 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) join074 subtree082
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192⟩) join074_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree082_valid (by decide +kernel))

private def join076 : Certificate := .splitZ (5120 / 8192) subtree068 join075

private theorem join076_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ join076 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ (5120 / 8192) subtree068 join075
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree068_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) join075_valid (by decide +kernel))

private def join077 : Certificate := .splitS (5120 / 8192) subtree067 join076

private theorem join077_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ join077 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ (5120 / 8192) subtree067 join076
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree067_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) join076_valid (by decide +kernel))

private def join078 : Certificate := .splitM (2048 / 8192) subtree066 join077

private theorem join078_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join078 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) subtree066 join077
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192⟩) subtree066_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) join077_valid (by decide +kernel))

private def join079 : Certificate := .splitR (2048 / 8192) join062 join078

private theorem join079_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join079 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) join062 join078
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩) join062_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join078_valid (by decide +kernel))

private def join080 : Certificate := .splitZ (6144 / 8192) join079 subtree083

private theorem join080_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join080 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) join079 subtree083
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join079_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree083_valid (by decide +kernel))

private def join081 : Certificate := .splitR (512 / 8192) subtree088 subtree089

private theorem join081_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join081 = true := by
  exact checked_splitR ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (512 / 8192) subtree088 subtree089
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree088_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree089_valid (by decide +kernel))

private def join082 : Certificate := .splitZ (6656 / 8192) subtree087 join081

private theorem join082_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join082 = true := by
  exact checked_splitZ ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (6656 / 8192) subtree087 join081
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree087_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join081_valid (by decide +kernel))

private def join083 : Certificate := .splitS (6656 / 8192) subtree086 join082

private theorem join083_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join083 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (6656 / 8192) subtree086 join082
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree086_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join082_valid (by decide +kernel))

private def join084 : Certificate := .splitM (1024 / 8192) subtree085 join083

private theorem join084_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ join084 = true := by
  exact checked_splitM ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) subtree085 join083
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree085_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join083_valid (by decide +kernel))

private def join085 : Certificate := .splitR (1024 / 8192) join084 subtree090

private theorem join085_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join085 = true := by
  exact checked_splitR ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) join084 subtree090
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩) join084_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree090_valid (by decide +kernel))

private def join086 : Certificate := .splitZ (7168 / 8192) join085 subtree091

private theorem join086_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join086 = true := by
  exact checked_splitZ ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) join085 subtree091
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join085_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree091_valid (by decide +kernel))

private def join087 : Certificate := .splitM (512 / 8192) subtree093 subtree094

private theorem join087_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ join087 = true := by
  exact checked_splitM ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) subtree093 subtree094
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩) subtree093_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree094_valid (by decide +kernel))

private def join088 : Certificate := .splitR (512 / 8192) join087 subtree095

private theorem join088_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join088 = true := by
  exact checked_splitR ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) join087 subtree095
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩) join087_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree095_valid (by decide +kernel))

private def join089 : Certificate := .splitZ (7680 / 8192) join088 subtree096

private theorem join089_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join089 = true := by
  exact checked_splitZ ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) join088 subtree096
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join088_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree096_valid (by decide +kernel))

private def join090 : Certificate := .splitS (7808 / 8192) subtree100 subtree101

private theorem join090_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩ join090 = true := by
  exact checked_splitS ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩ (7808 / 8192) subtree100 subtree101
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩) subtree100_valid (by decide +kernel))
    (checked_at (documented := ⟨7808 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩) subtree101_valid (by decide +kernel))

private def join091 : Certificate := .splitR (384 / 8192) subtree102 subtree103

private theorem join091_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ join091 = true := by
  exact checked_splitR ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ (384 / 8192) subtree102 subtree103
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 384 / 8192, 768 / 8192, 1024 / 8192⟩) subtree102_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 384 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) subtree103_valid (by decide +kernel))

private def join092 : Certificate := .splitZ (7808 / 8192) join091 subtree104

private theorem join092_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ join092 = true := by
  exact checked_splitZ ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ (7808 / 8192) join091 subtree104
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) join091_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7808 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) subtree104_valid (by decide +kernel))

private def join093 : Certificate := .splitS (7808 / 8192) join092 subtree105

private theorem join093_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ join093 = true := by
  exact checked_splitS ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ (7808 / 8192) join092 subtree105
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) join092_valid (by decide +kernel))
    (checked_at (documented := ⟨7808 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) subtree105_valid (by decide +kernel))

private def join094 : Certificate := .splitM (768 / 8192) join090 join093

private theorem join094_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join094 = true := by
  exact checked_splitM ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (768 / 8192) join090 join093
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩) join090_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) join093_valid (by decide +kernel))

private def join095 : Certificate := .splitR (256 / 8192) subtree099 join094

private theorem join095_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join095 = true := by
  exact checked_splitR ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (256 / 8192) subtree099 join094
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192⟩) subtree099_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join094_valid (by decide +kernel))

private def join096 : Certificate := .splitZ (7936 / 8192) join095 subtree106

private theorem join096_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join096 = true := by
  exact checked_splitZ ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (7936 / 8192) join095 subtree106
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join095_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7936 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree106_valid (by decide +kernel))

private def join097 : Certificate := .splitS (7936 / 8192) join096 subtree107

private theorem join097_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join097 = true := by
  exact checked_splitS ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (7936 / 8192) join096 subtree107
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join096_valid (by decide +kernel))
    (checked_at (documented := ⟨7936 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree107_valid (by decide +kernel))

private def join098 : Certificate := .splitM (512 / 8192) subtree098 join097

private theorem join098_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ join098 = true := by
  exact checked_splitM ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) subtree098 join097
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩) subtree098_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join097_valid (by decide +kernel))

private def join099 : Certificate := .splitR (512 / 8192) join098 subtree108

private theorem join099_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join099 = true := by
  exact checked_splitR ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) join098 subtree108
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩) join098_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree108_valid (by decide +kernel))

private def join100 : Certificate := .splitZ (7680 / 8192) subtree097 join099

private theorem join100_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join100 = true := by
  exact checked_splitZ ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) subtree097 join099
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree097_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join099_valid (by decide +kernel))

private def join101 : Certificate := .splitS (7680 / 8192) join089 join100

private theorem join101_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join101 = true := by
  exact checked_splitS ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) join089 join100
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join089_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join100_valid (by decide +kernel))

private def join102 : Certificate := .splitR (256 / 8192) subtree111 subtree112

private theorem join102_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ join102 = true := by
  exact checked_splitR ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ (256 / 8192) subtree111 subtree112
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 256 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree111_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree112_valid (by decide +kernel))

private def join103 : Certificate := .splitZ (7424 / 8192) subtree110 join102

private theorem join103_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ join103 = true := by
  exact checked_splitZ ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ (7424 / 8192) subtree110 join102
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7424 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree110_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) join102_valid (by decide +kernel))

private def join104 : Certificate := .splitS (7424 / 8192) subtree109 join103

private theorem join104_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ join104 = true := by
  exact checked_splitS ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ (7424 / 8192) subtree109 join103
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree109_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) join103_valid (by decide +kernel))

private def join105 : Certificate := .splitM (1536 / 8192) join104 subtree113

private theorem join105_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩ join105 = true := by
  exact checked_splitM ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩ (1536 / 8192) join104 subtree113
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) join104_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree113_valid (by decide +kernel))

private def join106 : Certificate := .splitS (7552 / 8192) subtree116 subtree117

private theorem join106_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩ join106 = true := by
  exact checked_splitS ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩ (7552 / 8192) subtree116 subtree117
    (checked_at (documented := ⟨7424 / 8192, 7552 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩) subtree116_valid (by decide +kernel))
    (checked_at (documented := ⟨7552 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩) subtree117_valid (by decide +kernel))

private def join107 : Certificate := .splitM (1280 / 8192) join106 subtree118

private theorem join107_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192⟩ join107 = true := by
  exact checked_splitM ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192⟩ (1280 / 8192) join106 subtree118
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩) join106_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1280 / 8192, 1536 / 8192⟩) subtree118_valid (by decide +kernel))

private def join108 : Certificate := .splitR (768 / 8192) join107 subtree119

private theorem join108_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ join108 = true := by
  exact checked_splitR ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ (768 / 8192) join107 subtree119
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192⟩) join107_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 768 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree119_valid (by decide +kernel))

private def join109 : Certificate := .splitZ (7424 / 8192) subtree115 join108

private theorem join109_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ join109 = true := by
  exact checked_splitZ ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ (7424 / 8192) subtree115 join108
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree115_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) join108_valid (by decide +kernel))

private def join110 : Certificate := .splitS (7424 / 8192) subtree114 join109

private theorem join110_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ join110 = true := by
  exact checked_splitS ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ (7424 / 8192) subtree114 join109
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree114_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) join109_valid (by decide +kernel))

private def join111 : Certificate := .splitR (768 / 8192) subtree120 subtree121

private theorem join111_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ join111 = true := by
  exact checked_splitR ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ (768 / 8192) subtree120 subtree121
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 768 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree120_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree121_valid (by decide +kernel))

private def join112 : Certificate := .splitZ (7424 / 8192) join111 subtree122

private theorem join112_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ join112 = true := by
  exact checked_splitZ ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ (7424 / 8192) join111 subtree122
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) join111_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree122_valid (by decide +kernel))

private def join113 : Certificate := .splitS (7424 / 8192) join112 subtree123

private theorem join113_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ join113 = true := by
  exact checked_splitS ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ (7424 / 8192) join112 subtree123
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) join112_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree123_valid (by decide +kernel))

private def join114 : Certificate := .splitM (1536 / 8192) join110 join113

private theorem join114_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join114 = true := by
  exact checked_splitM ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (1536 / 8192) join110 join113
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) join110_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) join113_valid (by decide +kernel))

private def join115 : Certificate := .splitR (512 / 8192) join105 join114

private theorem join115_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join115 = true := by
  exact checked_splitR ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (512 / 8192) join105 join114
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩) join105_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join114_valid (by decide +kernel))

private def join116 : Certificate := .splitZ (7680 / 8192) join115 subtree124

private theorem join116_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join116 = true := by
  exact checked_splitZ ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (7680 / 8192) join115 subtree124
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join115_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree124_valid (by decide +kernel))

private def join117 : Certificate := .splitS (7680 / 8192) join116 subtree125

private theorem join117_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join117 = true := by
  exact checked_splitS ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (7680 / 8192) join116 subtree125
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join116_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree125_valid (by decide +kernel))

private def join118 : Certificate := .splitM (1024 / 8192) join101 join117

private theorem join118_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ join118 = true := by
  exact checked_splitM ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) join101 join117
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join101_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join117_valid (by decide +kernel))

private def join119 : Certificate := .splitR (1024 / 8192) join118 subtree126

private theorem join119_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join119 = true := by
  exact checked_splitR ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) join118 subtree126
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩) join118_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree126_valid (by decide +kernel))

private def join120 : Certificate := .splitZ (7168 / 8192) subtree092 join119

private theorem join120_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join120 = true := by
  exact checked_splitZ ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) subtree092 join119
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree092_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join119_valid (by decide +kernel))

private def join121 : Certificate := .splitS (7168 / 8192) join086 join120

private theorem join121_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join121 = true := by
  exact checked_splitS ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) join086 join120
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join086_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join120_valid (by decide +kernel))

private def join122 : Certificate := .splitR (512 / 8192) subtree129 subtree130

private theorem join122_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ join122 = true := by
  exact checked_splitR ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ (512 / 8192) subtree129 subtree130
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 512 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree129_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree130_valid (by decide +kernel))

private def join123 : Certificate := .splitZ (6656 / 8192) subtree128 join122

private theorem join123_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ join123 = true := by
  exact checked_splitZ ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) subtree128 join122
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree128_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) join122_valid (by decide +kernel))

private def join124 : Certificate := .splitS (6656 / 8192) subtree127 join123

private theorem join124_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ join124 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) subtree127 join123
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree127_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) join123_valid (by decide +kernel))

private def join125 : Certificate := .splitM (3072 / 8192) join124 subtree131

private theorem join125_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩ join125 = true := by
  exact checked_splitM ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) join124 subtree131
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) join124_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree131_valid (by decide +kernel))

private def join126 : Certificate := .splitS (6400 / 8192) subtree133 subtree134

private theorem join126_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ join126 = true := by
  exact checked_splitS ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ (6400 / 8192) subtree133 subtree134
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩) subtree133_valid (by decide +kernel))
    (checked_at (documented := ⟨6400 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩) subtree134_valid (by decide +kernel))

private def join127 : Certificate := .splitM (2560 / 8192) subtree132 join126

private theorem join127_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩ join127 = true := by
  exact checked_splitM ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩ (2560 / 8192) subtree132 join126
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩) subtree132_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩) join126_valid (by decide +kernel))

private def join128 : Certificate := .splitR (1536 / 8192) join127 subtree135

private theorem join128_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join128 = true := by
  exact checked_splitR ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (1536 / 8192) join127 subtree135
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩) join127_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree135_valid (by decide +kernel))

private def join129 : Certificate := .splitZ (6656 / 8192) join128 subtree136

private theorem join129_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join129 = true := by
  exact checked_splitZ ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) join128 subtree136
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join128_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree136_valid (by decide +kernel))

private def join130 : Certificate := .splitS (6912 / 8192) subtree138 subtree139

private theorem join130_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ join130 = true := by
  exact checked_splitS ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ (6912 / 8192) subtree138 subtree139
    (checked_at (documented := ⟨6656 / 8192, 6912 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩) subtree138_valid (by decide +kernel))
    (checked_at (documented := ⟨6912 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩) subtree139_valid (by decide +kernel))

private def join131 : Certificate := .splitM (2560 / 8192) join130 subtree140

private theorem join131_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩ join131 = true := by
  exact checked_splitM ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩ (2560 / 8192) join130 subtree140
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩) join130_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩) subtree140_valid (by decide +kernel))

private def join132 : Certificate := .splitR (1536 / 8192) join131 subtree141

private theorem join132_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join132 = true := by
  exact checked_splitR ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (1536 / 8192) join131 subtree141
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩) join131_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1536 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree141_valid (by decide +kernel))

private def join133 : Certificate := .splitZ (6656 / 8192) subtree137 join132

private theorem join133_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join133 = true := by
  exact checked_splitZ ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) subtree137 join132
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree137_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join132_valid (by decide +kernel))

private def join134 : Certificate := .splitS (6656 / 8192) join129 join133

private theorem join134_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join134 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) join129 join133
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join129_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join133_valid (by decide +kernel))

private def join135 : Certificate := .splitZ (6272 / 8192) subtree145 subtree146

private theorem join135_valid : check ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ join135 = true := by
  exact checked_splitZ ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ (6272 / 8192) subtree145 subtree146
    (checked_at (documented := ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6272 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) subtree145_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6272 / 8192, 6272 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) subtree146_valid (by decide +kernel))

private def join136 : Certificate := .splitS (6272 / 8192) join135 subtree147

private theorem join136_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ join136 = true := by
  exact checked_splitS ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ (6272 / 8192) join135 subtree147
    (checked_at (documented := ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) join135_valid (by decide +kernel))
    (checked_at (documented := ⟨6272 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) subtree147_valid (by decide +kernel))

private def join137 : Certificate := .splitM (3328 / 8192) subtree144 join136

private theorem join137_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ join137 = true := by
  exact checked_splitM ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ (3328 / 8192) subtree144 join136
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3328 / 8192⟩) subtree144_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) join136_valid (by decide +kernel))

private def join138 : Certificate := .splitR (1792 / 8192) subtree143 join137

private theorem join138_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ join138 = true := by
  exact checked_splitR ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ (1792 / 8192) subtree143 join137
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 1792 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree143_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) join137_valid (by decide +kernel))

private def join139 : Certificate := .splitZ (6400 / 8192) join138 subtree148

private theorem join139_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ join139 = true := by
  exact checked_splitZ ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ (6400 / 8192) join138 subtree148
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) join138_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6400 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree148_valid (by decide +kernel))

private def join140 : Certificate := .splitS (6400 / 8192) join139 subtree149

private theorem join140_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ join140 = true := by
  exact checked_splitS ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ (6400 / 8192) join139 subtree149
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) join139_valid (by decide +kernel))
    (checked_at (documented := ⟨6400 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree149_valid (by decide +kernel))

private def join141 : Certificate := .splitM (3584 / 8192) join140 subtree150

private theorem join141_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join141 = true := by
  exact checked_splitM ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (3584 / 8192) join140 subtree150
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) join140_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree150_valid (by decide +kernel))

private def join142 : Certificate := .splitR (1536 / 8192) subtree142 join141

private theorem join142_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join142 = true := by
  exact checked_splitR ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (1536 / 8192) subtree142 join141
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree142_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join141_valid (by decide +kernel))

private def join143 : Certificate := .splitZ (6656 / 8192) join142 subtree151

private theorem join143_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join143 = true := by
  exact checked_splitZ ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (6656 / 8192) join142 subtree151
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join142_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree151_valid (by decide +kernel))

private def join144 : Certificate := .splitS (6656 / 8192) join143 subtree152

private theorem join144_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join144 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (6656 / 8192) join143 subtree152
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join143_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree152_valid (by decide +kernel))

private def join145 : Certificate := .splitM (3072 / 8192) join134 join144

private theorem join145_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join145 = true := by
  exact checked_splitM ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) join134 join144
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join134_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join144_valid (by decide +kernel))

private def join146 : Certificate := .splitR (1024 / 8192) join125 join145

private theorem join146_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join146 = true := by
  exact checked_splitR ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (1024 / 8192) join125 join145
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩) join125_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join145_valid (by decide +kernel))

private def join147 : Certificate := .splitZ (7168 / 8192) join146 subtree153

private theorem join147_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join147 = true := by
  exact checked_splitZ ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (7168 / 8192) join146 subtree153
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join146_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree153_valid (by decide +kernel))

private def join148 : Certificate := .splitS (7168 / 8192) join147 subtree154

private theorem join148_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join148 = true := by
  exact checked_splitS ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (7168 / 8192) join147 subtree154
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join147_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree154_valid (by decide +kernel))

private def join149 : Certificate := .splitM (2048 / 8192) join121 join148

private theorem join149_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ join149 = true := by
  exact checked_splitM ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) join121 join148
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join121_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join148_valid (by decide +kernel))

private def join150 : Certificate := .splitR (2048 / 8192) join149 subtree155

private theorem join150_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join150 = true := by
  exact checked_splitR ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) join149 subtree155
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩) join149_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree155_valid (by decide +kernel))

private def join151 : Certificate := .splitZ (6144 / 8192) subtree084 join150

private theorem join151_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join151 = true := by
  exact checked_splitZ ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) subtree084 join150
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree084_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join150_valid (by decide +kernel))

private def join152 : Certificate := .splitS (6144 / 8192) join080 join151

private theorem join152_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join152 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) join080 join151
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join080_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join151_valid (by decide +kernel))

private def join153 : Certificate := .splitR (1024 / 8192) subtree158 subtree159

private theorem join153_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ join153 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ (1024 / 8192) subtree158 subtree159
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 1024 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree158_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree159_valid (by decide +kernel))

private def join154 : Certificate := .splitZ (5120 / 8192) subtree157 join153

private theorem join154_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ join154 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree157 join153
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree157_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) join153_valid (by decide +kernel))

private def join155 : Certificate := .splitS (5120 / 8192) subtree156 join154

private theorem join155_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ join155 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree156 join154
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree156_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) join154_valid (by decide +kernel))

private def join156 : Certificate := .splitM (6144 / 8192) join155 subtree160

private theorem join156_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ join156 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join155 subtree160
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) join155_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree160_valid (by decide +kernel))

private def join157 : Certificate := .splitR (2816 / 8192) subtree167 subtree168

private theorem join157_valid : check ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ join157 = true := by
  exact checked_splitR ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ (2816 / 8192) subtree167 subtree168
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 2816 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree167_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2816 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree168_valid (by decide +kernel))

private def join158 : Certificate := .splitZ (4864 / 8192) subtree166 join157

private theorem join158_valid : check ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ join158 = true := by
  exact checked_splitZ ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ (4864 / 8192) subtree166 join157
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 4864 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree166_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) join157_valid (by decide +kernel))

private def join159 : Certificate := .splitS (4864 / 8192) subtree165 join158

private theorem join159_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ join159 = true := by
  exact checked_splitS ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ (4864 / 8192) subtree165 join158
    (checked_at (documented := ⟨4608 / 8192, 4864 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree165_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) join158_valid (by decide +kernel))

private def join160 : Certificate := .splitM (5632 / 8192) join159 subtree169

private theorem join160_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ join160 = true := by
  exact checked_splitM ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ (5632 / 8192) join159 subtree169
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) join159_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree169_valid (by decide +kernel))

private def join161 : Certificate := .splitR (2560 / 8192) subtree164 join160

private theorem join161_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ join161 = true := by
  exact checked_splitR ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ (2560 / 8192) subtree164 join160
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 2560 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree164_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) join160_valid (by decide +kernel))

private def join162 : Certificate := .splitZ (4608 / 8192) subtree163 join161

private theorem join162_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ join162 = true := by
  exact checked_splitZ ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) subtree163 join161
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree163_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) join161_valid (by decide +kernel))

private def join163 : Certificate := .splitS (4608 / 8192) subtree162 join162

private theorem join163_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ join163 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) subtree162 join162
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree162_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) join162_valid (by decide +kernel))

private def join164 : Certificate := .splitM (5120 / 8192) subtree161 join163

private theorem join164_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ join164 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree161 join163
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree161_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) join163_valid (by decide +kernel))

private def join165 : Certificate := .splitZ (4352 / 8192) subtree173 subtree174

private theorem join165_valid : check ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ join165 = true := by
  exact checked_splitZ ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ (4352 / 8192) subtree173 subtree174
    (checked_at (documented := ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4352 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree173_valid (by decide +kernel))
    (checked_at (documented := ⟨4352 / 8192, 4608 / 8192, 4352 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree174_valid (by decide +kernel))

private def join166 : Certificate := .splitS (4352 / 8192) subtree172 join165

private theorem join166_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ join166 = true := by
  exact checked_splitS ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ (4352 / 8192) subtree172 join165
    (checked_at (documented := ⟨4096 / 8192, 4352 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree172_valid (by decide +kernel))
    (checked_at (documented := ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) join165_valid (by decide +kernel))

private def join167 : Certificate := .splitM (5632 / 8192) subtree171 join166

private theorem join167_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ join167 = true := by
  exact checked_splitM ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ (5632 / 8192) subtree171 join166
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree171_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) join166_valid (by decide +kernel))

private def join168 : Certificate := .splitR (3584 / 8192) join167 subtree175

private theorem join168_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join168 = true := by
  exact checked_splitR ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (3584 / 8192) join167 subtree175
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩) join167_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree175_valid (by decide +kernel))

private def join169 : Certificate := .splitZ (4608 / 8192) join168 subtree176

private theorem join169_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join169 = true := by
  exact checked_splitZ ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) join168 subtree176
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join168_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree176_valid (by decide +kernel))

private def join170 : Certificate := .splitR (3584 / 8192) subtree177 subtree178

private theorem join170_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join170 = true := by
  exact checked_splitR ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (3584 / 8192) subtree177 subtree178
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree177_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree178_valid (by decide +kernel))

private def join171 : Certificate := .splitZ (4864 / 8192) subtree180 subtree181

private theorem join171_valid : check ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ join171 = true := by
  exact checked_splitZ ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ (4864 / 8192) subtree180 subtree181
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 4864 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree180_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree181_valid (by decide +kernel))

private def join172 : Certificate := .splitS (4864 / 8192) subtree179 join171

private theorem join172_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ join172 = true := by
  exact checked_splitS ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ (4864 / 8192) subtree179 join171
    (checked_at (documented := ⟨4608 / 8192, 4864 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree179_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) join171_valid (by decide +kernel))

private def join173 : Certificate := .splitM (5632 / 8192) join172 subtree182

private theorem join173_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ join173 = true := by
  exact checked_splitM ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ (5632 / 8192) join172 subtree182
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) join172_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree182_valid (by decide +kernel))

private def join174 : Certificate := .splitR (3584 / 8192) join173 subtree183

private theorem join174_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join174 = true := by
  exact checked_splitR ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (3584 / 8192) join173 subtree183
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩) join173_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree183_valid (by decide +kernel))

private def join175 : Certificate := .splitZ (4608 / 8192) join170 join174

private theorem join175_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join175 = true := by
  exact checked_splitZ ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) join170 join174
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join170_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join174_valid (by decide +kernel))

private def join176 : Certificate := .splitS (4608 / 8192) join169 join175

private theorem join176_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join176 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) join169 join175
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join169_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join175_valid (by decide +kernel))

private def join177 : Certificate := .splitM (5120 / 8192) subtree170 join176

private theorem join177_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join177 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree170 join176
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree170_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join176_valid (by decide +kernel))

private def join178 : Certificate := .splitR (3072 / 8192) join164 join177

private theorem join178_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join178 = true := by
  exact checked_splitR ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (3072 / 8192) join164 join177
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩) join164_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join177_valid (by decide +kernel))

private def join179 : Certificate := .splitZ (5120 / 8192) join178 subtree184

private theorem join179_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join179 = true := by
  exact checked_splitZ ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join178 subtree184
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join178_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree184_valid (by decide +kernel))

private def join180 : Certificate := .splitM (5120 / 8192) subtree186 subtree187

private theorem join180_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join180 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree186 subtree187
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree186_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree187_valid (by decide +kernel))

private def join181 : Certificate := .splitR (3072 / 8192) subtree185 join180

private theorem join181_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join181 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (3072 / 8192) subtree185 join180
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree185_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join180_valid (by decide +kernel))

private def join182 : Certificate := .splitM (4352 / 8192) subtree191 subtree192

private theorem join182_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join182 = true := by
  exact checked_splitM ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (4352 / 8192) subtree191 subtree192
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩) subtree191_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4352 / 8192, 4608 / 8192⟩) subtree192_valid (by decide +kernel))

private def join183 : Certificate := .splitR (2304 / 8192) subtree190 join182

private theorem join183_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join183 = true := by
  exact checked_splitR ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (2304 / 8192) subtree190 join182
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2304 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree190_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join182_valid (by decide +kernel))

private def join184 : Certificate := .splitZ (5376 / 8192) subtree189 join183

private theorem join184_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join184 = true := by
  exact checked_splitZ ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (5376 / 8192) subtree189 join183
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree189_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join183_valid (by decide +kernel))

private def join185 : Certificate := .splitS (5376 / 8192) subtree188 join184

private theorem join185_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join185 = true := by
  exact checked_splitS ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (5376 / 8192) subtree188 join184
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree188_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join184_valid (by decide +kernel))

private def join186 : Certificate := .splitM (4608 / 8192) join185 subtree193

private theorem join186_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ join186 = true := by
  exact checked_splitM ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ (4608 / 8192) join185 subtree193
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join185_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree193_valid (by decide +kernel))

private def join187 : Certificate := .splitM (4352 / 8192) subtree196 subtree197

private theorem join187_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4608 / 8192⟩ join187 = true := by
  exact checked_splitM ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4608 / 8192⟩ (4352 / 8192) subtree196 subtree197
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4352 / 8192⟩) subtree196_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4352 / 8192, 4608 / 8192⟩) subtree197_valid (by decide +kernel))

private def join188 : Certificate := .splitR (2816 / 8192) join187 subtree198

private theorem join188_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ join188 = true := by
  exact checked_splitR ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ (2816 / 8192) join187 subtree198
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4608 / 8192⟩) join187_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2816 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree198_valid (by decide +kernel))

private def join189 : Certificate := .splitZ (5376 / 8192) subtree195 join188

private theorem join189_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ join189 = true := by
  exact checked_splitZ ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ (5376 / 8192) subtree195 join188
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree195_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) join188_valid (by decide +kernel))

private def join190 : Certificate := .splitS (5376 / 8192) subtree194 join189

private theorem join190_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ join190 = true := by
  exact checked_splitS ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ (5376 / 8192) subtree194 join189
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree194_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) join189_valid (by decide +kernel))

private def join191 : Certificate := .splitM (4864 / 8192) subtree199 subtree200

private theorem join191_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 5120 / 8192⟩ join191 = true := by
  exact checked_splitM ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 5120 / 8192⟩ (4864 / 8192) subtree199 subtree200
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 4864 / 8192⟩) subtree199_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4864 / 8192, 5120 / 8192⟩) subtree200_valid (by decide +kernel))

private def join192 : Certificate := .splitR (2816 / 8192) join191 subtree201

private theorem join192_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ join192 = true := by
  exact checked_splitR ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ (2816 / 8192) join191 subtree201
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 5120 / 8192⟩) join191_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2816 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree201_valid (by decide +kernel))

private def join193 : Certificate := .splitZ (5376 / 8192) join192 subtree202

private theorem join193_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ join193 = true := by
  exact checked_splitZ ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ (5376 / 8192) join192 subtree202
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) join192_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree202_valid (by decide +kernel))

private def join194 : Certificate := .splitZ (5376 / 8192) subtree203 subtree204

private theorem join194_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ join194 = true := by
  exact checked_splitZ ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ (5376 / 8192) subtree203 subtree204
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree203_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree204_valid (by decide +kernel))

private def join195 : Certificate := .splitS (5376 / 8192) join193 join194

private theorem join195_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ join195 = true := by
  exact checked_splitS ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ (5376 / 8192) join193 join194
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) join193_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) join194_valid (by decide +kernel))

private def join196 : Certificate := .splitM (4608 / 8192) join190 join195

private theorem join196_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join196 = true := by
  exact checked_splitM ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (4608 / 8192) join190 join195
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) join190_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) join195_valid (by decide +kernel))

private def join197 : Certificate := .splitR (2560 / 8192) join186 join196

private theorem join197_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join197 = true := by
  exact checked_splitR ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (2560 / 8192) join186 join196
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩) join186_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join196_valid (by decide +kernel))

private def join198 : Certificate := .splitZ (5632 / 8192) join197 subtree205

private theorem join198_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join198 = true := by
  exact checked_splitZ ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (5632 / 8192) join197 subtree205
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join197_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree205_valid (by decide +kernel))

private def join199 : Certificate := .splitR (2560 / 8192) subtree206 subtree207

private theorem join199_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join199 = true := by
  exact checked_splitR ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (2560 / 8192) subtree206 subtree207
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree206_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree207_valid (by decide +kernel))

private def join200 : Certificate := .splitS (5760 / 8192) subtree209 subtree210

private theorem join200_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ join200 = true := by
  exact checked_splitS ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ (5760 / 8192) subtree209 subtree210
    (checked_at (documented := ⟨5632 / 8192, 5760 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩) subtree209_valid (by decide +kernel))
    (checked_at (documented := ⟨5760 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩) subtree210_valid (by decide +kernel))

private def join201 : Certificate := .splitM (4352 / 8192) join200 subtree211

private theorem join201_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join201 = true := by
  exact checked_splitM ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (4352 / 8192) join200 subtree211
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩) join200_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4352 / 8192, 4608 / 8192⟩) subtree211_valid (by decide +kernel))

private def join202 : Certificate := .splitR (2304 / 8192) subtree208 join201

private theorem join202_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join202 = true := by
  exact checked_splitR ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (2304 / 8192) subtree208 join201
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2304 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree208_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join201_valid (by decide +kernel))

private def join203 : Certificate := .splitZ (5888 / 8192) join202 subtree212

private theorem join203_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join203 = true := by
  exact checked_splitZ ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (5888 / 8192) join202 subtree212
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join202_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree212_valid (by decide +kernel))

private def join204 : Certificate := .splitS (5888 / 8192) join203 subtree213

private theorem join204_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join204 = true := by
  exact checked_splitS ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (5888 / 8192) join203 subtree213
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join203_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree213_valid (by decide +kernel))

private def join205 : Certificate := .splitM (4608 / 8192) join204 subtree214

private theorem join205_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ join205 = true := by
  exact checked_splitM ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ (4608 / 8192) join204 subtree214
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join204_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree214_valid (by decide +kernel))

private def join206 : Certificate := .splitR (2560 / 8192) join205 subtree215

private theorem join206_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join206 = true := by
  exact checked_splitR ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (2560 / 8192) join205 subtree215
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩) join205_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree215_valid (by decide +kernel))

private def join207 : Certificate := .splitZ (5632 / 8192) join199 join206

private theorem join207_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join207 = true := by
  exact checked_splitZ ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (5632 / 8192) join199 join206
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join199_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join206_valid (by decide +kernel))

private def join208 : Certificate := .splitS (5632 / 8192) join198 join207

private theorem join208_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join208 = true := by
  exact checked_splitS ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (5632 / 8192) join198 join207
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join198_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join207_valid (by decide +kernel))

private def join209 : Certificate := .splitM (5120 / 8192) join208 subtree216

private theorem join209_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ join209 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join208 subtree216
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join208_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree216_valid (by decide +kernel))

private def join210 : Certificate := .splitR (3072 / 8192) join209 subtree217

private theorem join210_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join210 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (3072 / 8192) join209 subtree217
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩) join209_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree217_valid (by decide +kernel))

private def join211 : Certificate := .splitZ (5120 / 8192) join181 join210

private theorem join211_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join211 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join181 join210
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join181_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join210_valid (by decide +kernel))

private def join212 : Certificate := .splitS (5120 / 8192) join179 join211

private theorem join212_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join212 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join179 join211
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join179_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join211_valid (by decide +kernel))

private def join213 : Certificate := .splitR (3584 / 8192) subtree219 subtree220

private theorem join213_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join213 = true := by
  exact checked_splitR ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree219 subtree220
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree219_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree220_valid (by decide +kernel))

private def join214 : Certificate := .splitZ (4608 / 8192) join213 subtree221

private theorem join214_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join214 = true := by
  exact checked_splitZ ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (4608 / 8192) join213 subtree221
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join213_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree221_valid (by decide +kernel))

private def join215 : Certificate := .splitS (4608 / 8192) join214 subtree222

private theorem join215_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join215 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (4608 / 8192) join214 subtree222
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join214_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree222_valid (by decide +kernel))

private def join216 : Certificate := .splitM (7168 / 8192) join215 subtree223

private theorem join216_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join216 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join215 subtree223
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join215_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree223_valid (by decide +kernel))

private def join217 : Certificate := .splitR (3072 / 8192) subtree218 join216

private theorem join217_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join217 = true := by
  exact checked_splitR ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree218 join216
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree218_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join216_valid (by decide +kernel))

private def join218 : Certificate := .splitZ (5120 / 8192) join217 subtree224

private theorem join218_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join218 = true := by
  exact checked_splitZ ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join217 subtree224
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join217_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree224_valid (by decide +kernel))

private def join219 : Certificate := .splitS (5120 / 8192) join218 subtree225

private theorem join219_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join219 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join218 subtree225
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join218_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree225_valid (by decide +kernel))

private def join220 : Certificate := .splitM (6144 / 8192) join212 join219

private theorem join220_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join220 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join212 join219
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join212_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join219_valid (by decide +kernel))

private def join221 : Certificate := .splitR (2048 / 8192) join156 join220

private theorem join221_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join221 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) join156 join220
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩) join156_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join220_valid (by decide +kernel))

private def join222 : Certificate := .splitZ (6144 / 8192) join221 subtree226

private theorem join222_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join222 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join221 subtree226
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join221_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree226_valid (by decide +kernel))

private def join223 : Certificate := .splitS (6144 / 8192) join222 subtree227

private theorem join223_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join223 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join222 subtree227
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join222_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree227_valid (by decide +kernel))

private def join224 : Certificate := .splitM (4096 / 8192) join152 join223

private theorem join224_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ join224 = true := by
  exact checked_splitM ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join152 join223
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join152_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join223_valid (by decide +kernel))

private def join225 : Certificate := .splitR (4096 / 8192) join224 subtree228

private theorem join225_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join225 = true := by
  exact checked_splitR ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join224 subtree228
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩) join224_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) subtree228_valid (by decide +kernel))

private def join226 : Certificate := .splitZ (4096 / 8192) join050 join225

private theorem join226_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join226 = true := by
  exact checked_splitZ ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join050 join225
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join050_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join225_valid (by decide +kernel))

private def join227 : Certificate := .splitS (4096 / 8192) join032 join226

private theorem join227_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join227 = true := by
  exact checked_splitS ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join032 join226
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join032_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join226_valid (by decide +kernel))

private def join228 : Certificate := .splitZ (2048 / 8192) subtree230 subtree231

private theorem join228_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ join228 = true := by
  exact checked_splitZ ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ (2048 / 8192) subtree230 subtree231
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree230_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree231_valid (by decide +kernel))

private def join229 : Certificate := .splitR (6144 / 8192) subtree232 subtree233

private theorem join229_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ join229 = true := by
  exact checked_splitR ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ (6144 / 8192) subtree232 subtree233
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree232_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 6144 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree233_valid (by decide +kernel))

private def join230 : Certificate := .splitZ (2048 / 8192) join229 subtree234

private theorem join230_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ join230 = true := by
  exact checked_splitZ ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ (2048 / 8192) join229 subtree234
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) join229_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree234_valid (by decide +kernel))

private def join231 : Certificate := .splitS (2048 / 8192) join228 join230

private theorem join231_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ join231 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ (2048 / 8192) join228 join230
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) join228_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) join230_valid (by decide +kernel))

private def join232 : Certificate := .splitM (12288 / 8192) join231 subtree235

private theorem join232_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ join232 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ (12288 / 8192) join231 subtree235
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) join231_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 12288 / 8192, 16384 / 8192⟩) subtree235_valid (by decide +kernel))

private def join233 : Certificate := .splitR (4096 / 8192) subtree229 join232

private theorem join233_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ join233 = true := by
  exact checked_splitR ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ (4096 / 8192) subtree229 join232
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 8192 / 8192, 16384 / 8192⟩) subtree229_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) join232_valid (by decide +kernel))

private def join234 : Certificate := .splitZ (4096 / 8192) join233 subtree236

private theorem join234_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ join234 = true := by
  exact checked_splitZ ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ (4096 / 8192) join233 subtree236
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) join233_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) subtree236_valid (by decide +kernel))

private def join235 : Certificate := .splitS (4096 / 8192) join234 subtree237

private theorem join235_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ join235 = true := by
  exact checked_splitS ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ (4096 / 8192) join234 subtree237
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) join234_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) subtree237_valid (by decide +kernel))

private def join236 : Certificate := .splitM (8192 / 8192) join227 join235

private theorem join236_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 16384 / 8192⟩ join236 = true := by
  exact checked_splitM ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 16384 / 8192⟩ (8192 / 8192) join227 join235
    (checked_at (documented := ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join227_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) join235_valid (by decide +kernel))

def uniformCertificate : Certificate := join236

theorem uniform_certificate_valid : check rootBox uniformCertificate = true := by
  exact checked_at join236_valid (by decide +kernel)

#print axioms uniform_certificate_valid

end FrameUniformCertificate
