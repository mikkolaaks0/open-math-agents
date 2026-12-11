import UniformNumericDefs

namespace FrameUniformCertificate

def subtree136 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree136_valid : check ⟨6144 / 8192, 6656 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree136 = true := by
  decide +kernel

def subtree137 : Certificate :=
  (.splitR (1536 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree137_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree137 = true := by
  decide +kernel

def subtree138 : Certificate :=
  (.splitZ (6912 / 8192)
  (.splitR (1280 / 8192)
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  (.splitZ (6784 / 8192)
  .empty
  (.splitR (1152 / 8192)
  (.splitM (2432 / 8192)
  (.splitS (6848 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (2432 / 8192)
  (.splitS (6848 / 8192)
  .empty
  .energy)
  (.splitS (6848 / 8192)
  .energy
  .energy))))))
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  (.splitZ (6784 / 8192)
  .energy
  (.splitR (1408 / 8192)
  (.splitM (2432 / 8192)
  (.splitS (6848 / 8192)
  .empty
  .energy)
  (.splitS (6848 / 8192)
  .energy
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree138_valid : check ⟨6656 / 8192, 6912 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ subtree138 = true := by
  decide +kernel

def subtree139 : Certificate :=
  (.splitZ (6912 / 8192)
  .energy
  (.splitR (1280 / 8192)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  (.splitZ (7040 / 8192)
  (.splitR (1152 / 8192)
  (.splitM (2176 / 8192)
  (.splitS (6976 / 8192)
  .empty
  .energy)
  (.splitS (6976 / 8192)
  .energy
  .energy))
  (.splitM (2176 / 8192)
  (.splitS (6976 / 8192)
  .empty
  .energy)
  (.splitS (6976 / 8192)
  .energy
  .energy)))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree139_valid : check ⟨6912 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ subtree139 = true := by
  decide +kernel

def subtree140 : Certificate :=
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (1280 / 8192)
  (.splitM (2816 / 8192)
  (.splitS (6784 / 8192)
  (.splitZ (6784 / 8192)
  (.splitR (1152 / 8192)
  .energy
  (.splitM (2688 / 8192)
  (.splitS (6720 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (2816 / 8192)
  (.splitS (6784 / 8192)
  (.splitZ (6784 / 8192)
  (.splitR (1408 / 8192)
  (.splitM (2688 / 8192)
  (.splitS (6720 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (2688 / 8192)
  (.splitS (6720 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree140_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ subtree140 = true := by
  decide +kernel

def subtree141 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree141_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1536 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree141 = true := by
  decide +kernel

def subtree142 : Certificate :=
  (.splitM (3584 / 8192)
  (.splitS (6400 / 8192)
  (.splitZ (6400 / 8192)
  (.splitR (1280 / 8192)
  (.splitM (3328 / 8192)
  (.splitS (6272 / 8192)
  .empty
  .energy)
  (.splitS (6272 / 8192)
  .energy
  .energy))
  (.splitM (3328 / 8192)
  (.splitS (6272 / 8192)
  .empty
  .energy)
  (.splitS (6272 / 8192)
  .energy
  .energy)))
  .energy)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree142_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree142 = true := by
  decide +kernel

def subtree143 : Certificate :=
  (.splitM (3328 / 8192)
  (.splitS (6272 / 8192)
  .empty
  (.splitZ (6272 / 8192)
  .empty
  (.splitR (1664 / 8192)
  (.splitM (3200 / 8192)
  .empty
  (.splitS (6336 / 8192)
  .empty
  .energy))
  (.splitM (3200 / 8192)
  (.splitS (6336 / 8192)
  .empty
  (.splitZ (6336 / 8192)
  .empty
  (.splitR (1728 / 8192)
  .empty
  (.splitM (3136 / 8192)
  .empty
  (.splitS (6368 / 8192)
  .empty
  .energy)))))
  (.splitS (6336 / 8192)
  .energy
  .energy)))))
  (.splitS (6272 / 8192)
  (.splitZ (6272 / 8192)
  (.splitR (1664 / 8192)
  .energy
  (.splitM (3456 / 8192)
  (.splitS (6208 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree143_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 1792 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree143 = true := by
  decide +kernel

end FrameUniformCertificate
