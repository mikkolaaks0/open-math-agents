import OMAStatements.S_arxiv_1910_07739

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f93b137642aff7f7e67dda16841888b381542ad8/proofs/arxiv-1910.07739.lean (previous record, independent proof)

open OMA.S_arxiv_1910_07739

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_07739.main := by
  decide +kernel
