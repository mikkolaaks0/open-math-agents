import UniformNumericDefs

namespace FrameUniformCertificate

def subtree120 : Certificate :=
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  (.splitZ (7296 / 8192)
  (.splitR (640 / 8192)
  .energy
  (.splitM (1664 / 8192)
  .empty
  (.splitS (7232 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7296 / 8192)
  .energy
  (.splitR (640 / 8192)
  .energy
  (.splitM (1664 / 8192)
  (.splitS (7360 / 8192)
  .energy
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree120_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 768 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree120 = true := by
  decide +kernel

def subtree121 : Certificate :=
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  (.splitZ (7296 / 8192)
  (.splitR (896 / 8192)
  (.splitM (1664 / 8192)
  .empty
  (.splitS (7232 / 8192)
  .empty
  .energy))
  (.splitM (1664 / 8192)
  .empty
  (.splitS (7232 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7296 / 8192)
  .energy
  (.splitR (896 / 8192)
  (.splitM (1664 / 8192)
  (.splitS (7360 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  (.splitS (7296 / 8192)
  (.splitZ (7296 / 8192)
  (.splitR (896 / 8192)
  .energy
  (.splitM (1920 / 8192)
  (.splitS (7232 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree121_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree121 = true := by
  decide +kernel

def subtree122 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree122_valid : check ⟨7168 / 8192, 7424 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree122 = true := by
  decide +kernel

def subtree123 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree123_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree123 = true := by
  decide +kernel

def subtree124 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree124_valid : check ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree124 = true := by
  decide +kernel

def subtree125 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree125_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree125 = true := by
  decide +kernel

def subtree126 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree126_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree126 = true := by
  decide +kernel

def subtree127 : Certificate :=
  (.splitZ (6656 / 8192)
  (.splitR (512 / 8192)
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  .energy))
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  (.splitZ (6400 / 8192)
  .empty
  (.splitR (768 / 8192)
  .energy
  (.splitM (2816 / 8192)
  .empty
  (.splitS (6528 / 8192)
  .empty
  .energy)))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree127_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree127 = true := by
  decide +kernel

end FrameUniformCertificate
