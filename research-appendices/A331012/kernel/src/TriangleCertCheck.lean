import TriangleCodeDefs
import TriangleRunCheck

namespace TriangleRecords

def unpackCodes : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, out => out
  | n+1, packed, out => unpackCodes n (packed >>> 30) ((packed % 1073741824) :: out)

def decodeCodes (words : List (ℕ × ℕ)) : List ℕ :=
  words.foldr (fun w out => unpackCodes w.1 w.2 out) []

def orderKey (c : ℕ) : ℕ := codeArea c * 1073741824 + c

def ascendingCodes : List ℕ → ℕ → Bool
  | [], _ => true
  | c::cs, last => decide (last < orderKey c) && ascendingCodes cs (orderKey c)

def validateCodes (lo hi n cap : ℕ) (xs : List ℕ) : Bool :=
  xs.length == n &&
  xs.all (fun c => decide (lo < codeArea c ∧ codeArea c ≤ hi)) &&
  ascendingCodes xs 0 &&
  runCheck cap (xs.map codeArea) 0 0

theorem ascending_sound (xs : List ℕ) (last : ℕ) (h : ascendingCodes xs last = true) :
    xs.Nodup ∧ ∀ c ∈ xs, last < orderKey c := by
  induction xs generalizing last with
  | nil => simp
  | cons c cs ih =>
    rw [ascendingCodes, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hnd, hlt⟩ := ih _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hm => (Nat.lt_irrefl _ (hlt c hm)), hnd⟩, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact lt_trans h.1 (hlt a ha)

end TriangleRecords
