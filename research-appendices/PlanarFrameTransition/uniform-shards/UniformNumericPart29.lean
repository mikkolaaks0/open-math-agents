import UniformNumericDefs

namespace FrameUniformCertificate

def subtree232 : Certificate :=
  (.splitM (10240 / 8192)
  (.splitS (3072 / 8192)
  (.splitZ (1024 / 8192)
  .energy
  (.splitR (5120 / 8192)
  .energy
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  (.splitZ (1536 / 8192)
  (.splitR (5632 / 8192)
  .energy
  (.splitM (8704 / 8192)
  .removal
  .energy))
  (.splitR (5632 / 8192)
  (.splitM (8704 / 8192)
  (.splitS (2304 / 8192)
  .removal
  .energy)
  .energy)
  (.splitM (8704 / 8192)
  .removal
  .energy)))
  .energy)
  .energy)))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree232_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree232 = true := by
  decide +kernel

def subtree233 : Certificate :=
  (.splitM (10240 / 8192)
  (.splitS (3072 / 8192)
  (.splitZ (1024 / 8192)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  .removal
  .removal)
  .energy)
  (.splitM (9216 / 8192)
  .removal
  .energy))
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  .removal
  .removal)
  .energy)
  (.splitM (9216 / 8192)
  .removal
  .energy)))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree233_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 6144 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree233 = true := by
  decide +kernel

def subtree234 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (10240 / 8192)
  (.splitS (3072 / 8192)
  (.splitZ (3072 / 8192)
  (.splitR (5120 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (4608 / 8192)
  .energy
  (.splitM (8704 / 8192)
  .energy
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (8704 / 8192)
  (.splitS (2304 / 8192)
  .removal
  .energy)
  .energy)
  .removal)
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (10240 / 8192)
  (.splitS (3072 / 8192)
  (.splitZ (3072 / 8192)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  .removal
  .removal)
  .energy)
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree234_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree234 = true := by
  decide +kernel

def subtree235 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree235_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 12288 / 8192, 16384 / 8192⟩ subtree235 = true := by
  decide +kernel

def subtree236 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree236_valid : check ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ subtree236 = true := by
  decide +kernel

def subtree237 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree237_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ subtree237 = true := by
  decide +kernel

end FrameUniformCertificate
