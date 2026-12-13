import OMAStatements.S_oeis_a213687

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a213687.lean (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a213687.main := by
  intro k t
  unfold OMA.S_oeis_a213687.esValue
  refine ⟨by positivity, ?_⟩
  push_cast
  field_simp (disch := positivity)
  ring
