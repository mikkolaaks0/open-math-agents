import TriangleAreas

namespace TriangleRecords

def mergeN : ℕ → List ℕ → List ℕ → List ℕ
  | 0, as, bs => as ++ bs
  | _+1, [], bs => bs
  | _+1, as, [] => as
  | fuel+1, a::as, b::bs =>
    if a ≤ b then a :: mergeN fuel as (b::bs) else b :: mergeN fuel (a::as) bs

def mergePairs : List (List ℕ) → List (List ℕ)
  | a::b::rest => mergeN (a.length+b.length) a b :: mergePairs rest
  | as => as

def mergeAll : ℕ → List (List ℕ) → List ℕ
  | 0, as => as.flatten
  | _+1, [] => []
  | _+1, [a] => a
  | fuel+1, as => mergeAll fuel (mergePairs as)

private theorem mergeN_perm (n : ℕ) (xs ys : List ℕ) :
    (mergeN n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      cases ys with
      | nil => simp [mergeN]
      | cons b ys =>
        rw [mergeN]
        split
        · exact (ih xs (b::ys)).cons a
        · exact List.perm_cons_append_cons b (ih (a::xs) ys)

private theorem mergePairs_perm (xs : List (List ℕ)) : (mergePairs xs).flatten.Perm xs.flatten := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons a b xs ih _ =>
    simpa only [mergePairs,List.flatten_cons,List.append_assoc] using
      (mergeN_perm (a.length+b.length) a b).append ih

theorem mergeAll_perm (n : ℕ) (xs : List (List ℕ)) : (mergeAll n xs).Perm xs.flatten := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    match xs with
    | [] => rfl
    | [x] => simp [mergeAll]
    | x::y::zs => exact (ih _).trans (mergePairs_perm (x::y::zs))

def runCheck (cap : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, run => decide (run ≤ cap)
  | y::ys, x, run =>
    if x = y then runCheck cap ys y (run+1)
    else decide (x < y ∧ run ≤ cap) && runCheck cap ys y 1

private theorem run_sound (xs : List ℕ) {cap last run : ℕ}
    (h : runCheck cap xs last run = true) (a : ℕ) :
    (a < last → xs.count a = 0) ∧ xs.count a + (if a=last then run else 0) ≤ cap := by
  induction xs generalizing last run with
  | nil =>
    have hr : run ≤ cap := of_decide_eq_true h
    refine ⟨fun _ => rfl,?_⟩
    by_cases ha : a=last <;> simp [ha,hr]
  | cons y ys ih =>
    by_cases he : last=y
    · subst y
      rw [runCheck,if_pos rfl] at h
      obtain ⟨hz,hc⟩ := ih h
      by_cases ha : a=last
      · subst a
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc
      · rw [List.count_cons_of_ne (Ne.symm ha)]
        simp only [if_neg ha] at hc ⊢
        exact ⟨hz,hc⟩
    · rw [runCheck,if_neg he,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hle,hr⟩,ht⟩ := h
      obtain ⟨hz,hc⟩ := ih ht
      by_cases hay : a=y
      · subst a
        have hnl := not_lt_of_ge hle.le
        simpa [Ne.symm he,hnl] using hc
      · rw [List.count_cons_of_ne (Ne.symm hay)]
        simp only [if_neg hay] at hc
        by_cases ha : a=last
        · subst a
          simp [hz hle,hr]
        · simp only [if_neg ha]
          exact ⟨fun hh => hz (lt_trans hh hle),hc⟩

def checkList (xs : List ℕ) (cap : ℕ) : Bool :=
  runCheck cap (mergeAll 30 (xs.map fun x => [x])) 0 0

theorem count_le_of_run {xs : List ℕ} {cap : ℕ} (h : runCheck cap xs 0 0 = true)
    (a : ℕ) : xs.count a ≤ cap := by
  simpa only [ite_self,Nat.add_zero] using (run_sound xs h a).2

theorem count_flatten_le_of_runCheck {parts : List (List ℕ)} {fuel cap : ℕ}
    (h : runCheck cap (mergeAll fuel parts) 0 0 = true) (a : ℕ) :
    parts.flatten.count a ≤ cap := by
  have hr := (run_sound _ h a).2
  simpa only [(mergeAll_perm fuel parts).count_eq,ite_self,Nat.add_zero] using hr

theorem count_le_of_checked {xs : List ℕ} {cap : ℕ} (h : checkList xs cap = true) (a : ℕ) :
    xs.count a ≤ cap := by
  have hp : (mergeAll 30 (xs.map fun x => [x])).Perm xs := by
    have hf : (xs.map fun x => [x]).flatten = xs := by
      clear h
      induction xs <;> simp_all
    simpa only [hf] using mergeAll_perm 30 (xs.map fun x => [x])
  have hr := (run_sound _ h a).2
  simpa only [hp.count_eq,ite_self,Nat.add_zero] using hr

end TriangleRecords
