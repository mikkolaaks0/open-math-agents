import UniformNumericDefs

namespace FrameUniformCertificate

def subtree152 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree152_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree152 = true := by
  decide +kernel

def subtree153 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree153_valid : check ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree153 = true := by
  decide +kernel

def subtree154 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree154_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree154 = true := by
  decide +kernel

def subtree155 : Certificate :=
  (.splitM (2048 / 8192)
  .empty
  (.splitS (7168 / 8192)
  (.splitZ (7168 / 8192)
  (.splitR (3072 / 8192)
  .energy
  .empty)
  .empty)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree155_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree155 = true := by
  decide +kernel

def subtree156 : Certificate :=
  (.splitZ (5120 / 8192)
  (.splitR (1024 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  .empty
  .energy))
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (1536 / 8192)
  .energy
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  .empty
  .energy)
  .energy))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree156_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree156 = true := by
  decide +kernel

def subtree157 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree157_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree157 = true := by
  decide +kernel

def subtree158 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  .energy
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree158_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 1024 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree158 = true := by
  decide +kernel

def subtree159 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  (.splitZ (5632 / 8192)
  (.splitR (1536 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (5376 / 8192)
  .energy
  .energy))
  (.splitM (4608 / 8192)
  (.splitS (5376 / 8192)
  .empty
  (.splitZ (5376 / 8192)
  .empty
  (.splitR (1792 / 8192)
  .energy
  .energy)))
  (.splitS (5376 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitZ (5632 / 8192)
  .energy
  (.splitR (1536 / 8192)
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  (.splitZ (5888 / 8192)
  (.splitR (1792 / 8192)
  (.splitM (4352 / 8192)
  .energy
  .energy)
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree159_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree159 = true := by
  decide +kernel

end FrameUniformCertificate
