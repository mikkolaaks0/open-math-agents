import OMAStatements.S_mo_475423

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/mo-475423.lean (via LTS Wiki)
open OMA.S_mo_475423

theorem OMA.solution : type_of% @OMA.S_mo_475423.main := by
  intro h
  have he := congrFun (h (Fin 2) (CoxeterMatrix.A 2)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide) 0 ![0,1]) 0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjacency, reflect, CoxeterMatrix.A,
    Matrix.of_apply] at he
