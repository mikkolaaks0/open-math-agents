import UniformNumericDefs

namespace FrameUniformCertificate

def subtree216 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree216_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree216 = true := by
  decide +kernel

def subtree217 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  (.splitZ (5632 / 8192)
  (.splitR (3584 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (5376 / 8192)
  (.splitZ (5376 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (5248 / 8192)
  .removal
  .energy))
  .empty)
  .empty)
  .energy))
  .empty)
  .empty)
  .energy)
  (.splitS (5632 / 8192)
  (.splitZ (5632 / 8192)
  (.splitR (3584 / 8192)
  (.splitM (5632 / 8192)
  (.splitS (5376 / 8192)
  (.splitZ (5376 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (5248 / 8192)
  .removal
  .energy)
  .energy)
  .empty)
  .energy)
  .energy)
  .energy)
  .empty)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree217_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree217 = true := by
  decide +kernel

def subtree218 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (4608 / 8192)
  (.splitZ (4608 / 8192)
  (.splitR (2560 / 8192)
  .energy
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree218_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree218 = true := by
  decide +kernel

def subtree219 : Certificate :=
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  (.splitZ (4224 / 8192)
  (.splitR (3456 / 8192)
  .energy
  .removal)
  .energy)
  (.splitZ (4224 / 8192)
  .energy
  (.splitR (3456 / 8192)
  .energy
  .removal)))
  .energy))
  .energy)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree219_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree219 = true := by
  decide +kernel

def subtree220 : Certificate :=
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  .removal
  (.splitZ (4224 / 8192)
  .removal
  .removal))
  .energy)
  .removal)
  .removal)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  .energy
  .energy)
  (.splitM (6400 / 8192)
  (.splitS (4480 / 8192)
  .removal
  .energy)
  .energy))
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  .energy
  .energy)
  .removal)))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree220_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree220 = true := by
  decide +kernel

def subtree221 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree221_valid : check ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree221 = true := by
  decide +kernel

def subtree222 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree222_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree222 = true := by
  decide +kernel

def subtree223 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree223_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree223 = true := by
  decide +kernel

end FrameUniformCertificate
