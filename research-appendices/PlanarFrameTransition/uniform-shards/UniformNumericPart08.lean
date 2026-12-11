import UniformNumericDefs

namespace FrameUniformCertificate

def subtree064 : Certificate :=
  (.splitM (3840 / 8192)
  (.splitS (6016 / 8192)
  .empty
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree064_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 1792 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree064 = true := by
  decide +kernel

def subtree065 : Certificate :=
  (.splitM (3840 / 8192)
  (.splitS (6016 / 8192)
  (.splitZ (6016 / 8192)
  (.splitR (1920 / 8192)
  .empty
  (.splitM (3712 / 8192)
  .empty
  (.splitS (5952 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6016 / 8192)
  .energy
  (.splitR (1920 / 8192)
  (.splitM (3712 / 8192)
  (.splitS (6080 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (3712 / 8192)
  (.splitS (6080 / 8192)
  .energy
  (.splitZ (6080 / 8192)
  .energy
  (.splitR (1984 / 8192)
  .energy
  (.splitM (3648 / 8192)
  (.splitS (6112 / 8192)
  .energy
  .energy)
  .energy))))
  .energy))))
  (.splitS (6016 / 8192)
  (.splitZ (6016 / 8192)
  (.splitR (1920 / 8192)
  .energy
  (.splitM (3968 / 8192)
  (.splitS (5952 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree065_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1792 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree065 = true := by
  decide +kernel

def subtree066 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree066_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192⟩ subtree066 = true := by
  decide +kernel

def subtree067 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree067_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree067 = true := by
  decide +kernel

def subtree068 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree068_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree068 = true := by
  decide +kernel

def subtree069 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree069_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree069 = true := by
  decide +kernel

def subtree070 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree070_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree070 = true := by
  decide +kernel

def subtree071 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree071_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree071 = true := by
  decide +kernel

end FrameUniformCertificate
