import UniformNumericDefs

namespace FrameUniformCertificate

def subtree024 : Certificate :=
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  .energy
  (.splitR (4608 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  (.splitZ (2816 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .energy
  (.splitM (7424 / 8192)
  (.splitS (3200 / 8192)
  .removal
  .energy)
  .energy)))
  .energy)
  .energy)
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  (.splitZ (2816 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  .removal)
  (.splitZ (2816 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  (.splitR (4864 / 8192)
  (.splitM (7424 / 8192)
  .removal
  .energy)
  .removal)))
  .energy)))
  (.splitZ (2560 / 8192)
  .energy
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (3840 / 8192)
  (.splitZ (2816 / 8192)
  .energy
  (.splitR (4864 / 8192)
  .energy
  .removal))
  .energy)
  .energy))))

set_option maxHeartbeats 1500000 in
theorem subtree024_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree024 = true := by
  decide +kernel

def subtree025 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .removal
  .removal)
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  .removal
  (.splitS (3328 / 8192)
  .removal
  .energy))
  .removal)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  .removal
  (.splitS (3328 / 8192)
  .removal
  .energy))
  .removal))
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  .energy
  .removal)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (3840 / 8192)
  .removal
  .energy)
  .energy)
  .removal))))

set_option maxHeartbeats 1500000 in
theorem subtree025_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree025 = true := by
  decide +kernel

def subtree026 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (3328 / 8192)
  .empty
  (.splitZ (3328 / 8192)
  .empty
  .removal))
  (.splitS (3328 / 8192)
  .removal
  (.splitZ (3328 / 8192)
  (.splitR (4352 / 8192)
  .energy
  .removal)
  .removal)))
  .removal)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree026_valid : check ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree026 = true := by
  decide +kernel

def subtree027 : Certificate :=
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (3840 / 8192)
  (.splitZ (3328 / 8192)
  .empty
  .removal)
  (.splitZ (3328 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .empty
  .removal)))
  (.splitS (3840 / 8192)
  (.splitZ (3328 / 8192)
  (.splitR (4352 / 8192)
  .energy
  (.splitM (6912 / 8192)
  .empty
  (.splitS (3712 / 8192)
  .removal
  .energy)))
  (.splitR (4352 / 8192)
  (.splitM (6912 / 8192)
  (.splitS (3712 / 8192)
  .removal
  .removal)
  (.splitS (3712 / 8192)
  .removal
  .energy))
  .removal))
  (.splitZ (3328 / 8192)
  .energy
  (.splitR (4352 / 8192)
  .energy
  (.splitM (6912 / 8192)
  .removal
  .energy)))))
  (.splitM (6656 / 8192)
  .removal
  (.splitS (3840 / 8192)
  .removal
  (.splitZ (3328 / 8192)
  .removal
  .removal))))

set_option maxHeartbeats 1500000 in
theorem subtree027_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree027 = true := by
  decide +kernel

def subtree028 : Certificate :=
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (3840 / 8192)
  .removal
  (.splitZ (3840 / 8192)
  .removal
  .removal))
  (.splitS (3840 / 8192)
  .removal
  (.splitZ (3840 / 8192)
  (.splitR (4352 / 8192)
  (.splitM (6912 / 8192)
  (.splitS (3968 / 8192)
  .removal
  .removal)
  .energy)
  .removal)
  .removal)))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree028_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree028 = true := by
  decide +kernel

def subtree029 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (4608 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  (.splitZ (3328 / 8192)
  (.splitR (4352 / 8192)
  (.splitM (7424 / 8192)
  (.splitS (3200 / 8192)
  .energy
  (.splitZ (3200 / 8192)
  .energy
  .removal))
  .energy)
  .removal)
  .removal)
  (.splitZ (3328 / 8192)
  (.splitR (4352 / 8192)
  .energy
  (.splitM (7424 / 8192)
  (.splitS (3456 / 8192)
  .removal
  .energy)
  .energy))
  (.splitR (4352 / 8192)
  .energy
  .removal)))
  .energy)
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  .removal
  .removal)
  .energy))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree029_valid : check ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree029 = true := by
  decide +kernel

def subtree030 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (3840 / 8192)
  (.splitZ (3328 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  .removal)
  .energy)
  .energy))
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (3840 / 8192)
  .removal
  .energy)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree030_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree030 = true := by
  decide +kernel

def subtree031 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .removal
  .removal)
  (.splitS (3584 / 8192)
  .removal
  (.splitZ (3584 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  .removal
  .energy)
  .empty)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree031_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree031 = true := by
  decide +kernel

end FrameUniformCertificate
