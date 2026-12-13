import OMAStatements.S_oeis_a358982

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a358982.lean#L5-L11 (via LTS Wiki)
-- OEIS A358982 by Martin Raab. Statement credit: @agchua.
-- Use the previous proof's witness 587, whose cube has digit sum 17 < 20.
-- Multiplying by a power of ten adds only zeros on both sides.
open OMA.S_oeis_a358982

theorem OMA.solution : type_of% @OMA.S_oeis_a358982.main :=
  Set.infinite_of_forall_exists_gt fun n => ⟨10 ^ n * 587, by
    show digitSum _ < digitSum _
    rw [mul_pow, ← pow_mul]
    simp (disch := decide) only [digitSum, Nat.digits_base_pow_mul]
    norm_num, by have : n < 10 ^ n := Nat.lt_pow_self (by decide); omega⟩
