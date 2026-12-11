import UniformNumericDefs

namespace FrameUniformCertificate

def subtree144 : Certificate :=
  (.splitS (6272 / 8192)
  .empty
  (.splitZ (6272 / 8192)
  .empty
  (.splitR (1920 / 8192)
  (.splitM (3200 / 8192)
  (.splitS (6336 / 8192)
  .empty
  (.splitZ (6336 / 8192)
  .empty
  (.splitR (1856 / 8192)
  (.splitM (3136 / 8192)
  .empty
  (.splitS (6368 / 8192)
  .empty
  .energy))
  .empty)))
  (.splitS (6336 / 8192)
  (.splitZ (6336 / 8192)
  (.splitR (1856 / 8192)
  (.splitM (3264 / 8192)
  .empty
  (.splitS (6304 / 8192)
  .empty
  .energy))
  (.splitM (3264 / 8192)
  .empty
  (.splitS (6304 / 8192)
  .empty
  .energy)))
  .energy)
  .energy))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree144_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3328 / 8192⟩ subtree144 = true := by
  decide +kernel

def subtree145 : Certificate :=
  (.splitR (1920 / 8192)
  (.splitM (3456 / 8192)
  (.splitS (6208 / 8192)
  .empty
  (.splitZ (6208 / 8192)
  .empty
  (.splitR (1856 / 8192)
  .energy
  (.splitM (3392 / 8192)
  (.splitS (6240 / 8192)
  .empty
  .energy)
  (.splitS (6240 / 8192)
  .energy
  .energy)))))
  (.splitS (6208 / 8192)
  .energy
  .energy))
  (.splitM (3456 / 8192)
  (.splitS (6208 / 8192)
  .empty
  (.splitZ (6208 / 8192)
  .empty
  (.splitR (1984 / 8192)
  (.splitM (3392 / 8192)
  (.splitS (6240 / 8192)
  .empty
  .energy)
  (.splitS (6240 / 8192)
  .energy
  .energy))
  .empty)))
  (.splitS (6208 / 8192)
  (.splitZ (6208 / 8192)
  (.splitR (1984 / 8192)
  (.splitM (3520 / 8192)
  (.splitS (6176 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (3520 / 8192)
  (.splitS (6176 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree145_valid : check ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6272 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ subtree145 = true := by
  decide +kernel

def subtree146 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree146_valid : check ⟨6144 / 8192, 6272 / 8192, 6272 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ subtree146 = true := by
  decide +kernel

def subtree147 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree147_valid : check ⟨6272 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ subtree147 = true := by
  decide +kernel

def subtree148 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree148_valid : check ⟨6144 / 8192, 6400 / 8192, 6400 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree148 = true := by
  decide +kernel

def subtree149 : Certificate :=
  (.splitZ (6400 / 8192)
  .energy
  (.splitR (1792 / 8192)
  (.splitM (3328 / 8192)
  (.splitS (6528 / 8192)
  (.splitZ (6528 / 8192)
  (.splitR (1664 / 8192)
  (.splitM (3200 / 8192)
  (.splitS (6464 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (3200 / 8192)
  (.splitS (6464 / 8192)
  (.splitZ (6464 / 8192)
  (.splitR (1728 / 8192)
  .energy
  .energy)
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree149_valid : check ⟨6400 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree149 = true := by
  decide +kernel

def subtree150 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree150_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree150 = true := by
  decide +kernel

def subtree151 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree151_valid : check ⟨6144 / 8192, 6656 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree151 = true := by
  decide +kernel

end FrameUniformCertificate
