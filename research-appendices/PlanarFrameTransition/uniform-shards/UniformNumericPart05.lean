import UniformNumericDefs

namespace FrameUniformCertificate

def subtree040 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree040_valid : check ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree040 = true := by
  decide +kernel

def subtree041 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree041_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩ subtree041 = true := by
  decide +kernel

def subtree042 : Certificate :=
  (.splitR (6144 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree042_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree042 = true := by
  decide +kernel

def subtree043 : Certificate :=
  (.splitS (5120 / 8192)
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (5120 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (4608 / 8192)
  (.splitM (5632 / 8192)
  .empty
  (.splitS (4352 / 8192)
  .removal
  (.splitZ (3840 / 8192)
  .empty
  .removal)))
  .empty))
  .energy))
  .empty))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree043_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree043 = true := by
  decide +kernel

def subtree044 : Certificate :=
  (.splitR (5120 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree044_valid : check ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree044 = true := by
  decide +kernel

def subtree045 : Certificate :=
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (3328 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .empty
  .removal))
  .energy)
  .energy)
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  .removal
  .energy)
  (.splitS (4352 / 8192)
  (.splitZ (3328 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .energy)
  .removal)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree045_valid : check ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree045 = true := by
  decide +kernel

def subtree046 : Certificate :=
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (3840 / 8192)
  (.splitR (4352 / 8192)
  (.splitM (6400 / 8192)
  .removal
  (.splitS (4224 / 8192)
  .removal
  .removal))
  .removal)
  .removal)
  (.splitZ (3840 / 8192)
  (.splitR (4352 / 8192)
  .energy
  .energy)
  (.splitR (4352 / 8192)
  (.splitM (6400 / 8192)
  .removal
  .energy)
  .energy)))
  .energy)
  (.splitM (6656 / 8192)
  .removal
  (.splitS (4352 / 8192)
  .removal
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree046_valid : check ⟨4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree046 = true := by
  decide +kernel

def subtree047 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree047_valid : check ⟨4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree047 = true := by
  decide +kernel

end FrameUniformCertificate
