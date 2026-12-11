import UniformNumericDefs

namespace FrameUniformCertificate

def subtree032 : Certificate :=
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  .removal
  .removal))

set_option maxHeartbeats 1500000 in
theorem subtree032_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree032 = true := by
  decide +kernel

def subtree033 : Certificate :=
  (.splitR (4096 / 8192)
  (.splitM (4096 / 8192)
  .empty
  (.splitS (2048 / 8192)
  .empty
  (.splitZ (6144 / 8192)
  (.splitR (2048 / 8192)
  .energy
  (.splitM (6144 / 8192)
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (5120 / 8192)
  (.splitR (3072 / 8192)
  .empty
  .removal)
  .empty))
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (5120 / 8192)
  (.splitR (3072 / 8192)
  .energy
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  (.splitR (3584 / 8192)
  .energy
  .removal)
  .empty))
  .energy))
  .empty))))
  .empty)))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree033_valid : check ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ subtree033 = true := by
  decide +kernel

def subtree034 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree034_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree034 = true := by
  decide +kernel

def subtree035 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree035_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree035 = true := by
  decide +kernel

def subtree036 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree036_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree036 = true := by
  decide +kernel

def subtree037 : Certificate :=
  (.splitS (5120 / 8192)
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (3072 / 8192)
  .empty
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (3584 / 8192)
  .empty
  (.splitM (5632 / 8192)
  .empty
  (.splitS (4352 / 8192)
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .empty
  .removal))
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .empty
  (.splitM (5888 / 8192)
  .empty
  (.splitS (4480 / 8192)
  .removal
  .energy))))))))
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree037_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree037 = true := by
  decide +kernel

def subtree038 : Certificate :=
  (.splitZ (3072 / 8192)
  .energy
  (.splitR (3072 / 8192)
  .energy
  (.splitM (7168 / 8192)
  (.splitS (4608 / 8192)
  (.splitZ (3584 / 8192)
  .energy
  (.splitR (3584 / 8192)
  .energy
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (3840 / 8192)
  .energy
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  (.splitZ (3968 / 8192)
  .empty
  (.splitR (3712 / 8192)
  .energy
  .removal))
  .energy)
  .energy)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  .removal
  .removal)
  (.splitS (4224 / 8192)
  (.splitZ (3968 / 8192)
  .removal
  .removal)
  .energy))))
  (.splitZ (3840 / 8192)
  .energy
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6400 / 8192)
  (.splitS (4480 / 8192)
  (.splitZ (3968 / 8192)
  .energy
  .removal)
  .energy)
  .energy))))
  .energy)))
  .energy)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree038_valid : check ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree038 = true := by
  decide +kernel

def subtree039 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree039_valid : check ⟨5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree039 = true := by
  decide +kernel

end FrameUniformCertificate
