import UniformNumericDefs

namespace FrameUniformCertificate

def subtree080 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree080_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2304 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree080 = true := by
  decide +kernel

def subtree081 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree081_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2560 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree081 = true := by
  decide +kernel

def subtree082 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree082_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree082 = true := by
  decide +kernel

def subtree083 : Certificate :=
  (.splitR (2048 / 8192)
  .energy
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree083_valid : check ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree083 = true := by
  decide +kernel

def subtree084 : Certificate :=
  (.splitR (2048 / 8192)
  .energy
  (.splitM (2048 / 8192)
  .empty
  (.splitS (7168 / 8192)
  (.splitZ (5120 / 8192)
  .empty
  (.splitR (3072 / 8192)
  .energy
  .empty))
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree084_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree084 = true := by
  decide +kernel

def subtree085 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree085_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree085 = true := by
  decide +kernel

def subtree086 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree086_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree086 = true := by
  decide +kernel

def subtree087 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree087_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree087 = true := by
  decide +kernel

end FrameUniformCertificate
