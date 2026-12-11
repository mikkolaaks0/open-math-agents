import UniformNumericDefs

namespace FrameUniformCertificate

def subtree224 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree224_valid : check ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree224 = true := by
  decide +kernel

def subtree225 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree225_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree225 = true := by
  decide +kernel

def subtree226 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree226_valid : check ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree226 = true := by
  decide +kernel

def subtree227 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree227_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree227 = true := by
  decide +kernel

def subtree228 : Certificate :=
  (.splitM (4096 / 8192)
  .empty
  (.splitS (6144 / 8192)
  (.splitZ (6144 / 8192)
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  (.splitS (5120 / 8192)
  (.splitZ (5120 / 8192)
  (.splitR (5120 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  .removal
  .energy))
  .empty)
  .empty)
  .energy)
  (.splitS (5120 / 8192)
  (.splitZ (5120 / 8192)
  (.splitR (5120 / 8192)
  (.splitM (7168 / 8192)
  (.splitS (4608 / 8192)
  (.splitZ (4608 / 8192)
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  .removal
  .removal)
  .energy)
  .empty)
  .energy)
  .energy)
  .energy)
  .empty)
  .energy)
  .energy))
  .empty)
  .empty)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree228_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ subtree228 = true := by
  decide +kernel

def subtree229 : Certificate :=
  (.splitM (12288 / 8192)
  (.splitS (2048 / 8192)
  .energy
  (.splitZ (2048 / 8192)
  .energy
  (.splitR (2048 / 8192)
  .energy
  (.splitM (10240 / 8192)
  .energy
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree229_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 8192 / 8192, 16384 / 8192⟩ subtree229 = true := by
  decide +kernel

def subtree230 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (10240 / 8192)
  (.splitS (1024 / 8192)
  .energy
  (.splitZ (1024 / 8192)
  .energy
  (.splitR (5120 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (1536 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (9216 / 8192)
  (.splitS (1536 / 8192)
  .removal
  (.splitZ (1536 / 8192)
  (.splitR (5632 / 8192)
  .energy
  .removal)
  (.splitR (5632 / 8192)
  (.splitM (8704 / 8192)
  .removal
  .energy)
  .removal)))
  .energy))))
  .energy)
  (.splitM (10240 / 8192)
  (.splitS (1024 / 8192)
  .removal
  (.splitZ (1024 / 8192)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  .removal
  .energy)
  .removal)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  .removal
  .energy)
  .removal)))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree230_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree230 = true := by
  decide +kernel

def subtree231 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (10240 / 8192)
  (.splitS (1024 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  (.splitR (5120 / 8192)
  .energy
  .removal)
  .empty))
  .energy)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree231_valid : check ⟨0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree231 = true := by
  decide +kernel

end FrameUniformCertificate
