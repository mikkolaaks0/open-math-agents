import UniformNumericDefs

namespace FrameUniformCertificate

def subtree000 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree000_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree000 = true := by
  decide +kernel

def subtree001 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree001_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree001 = true := by
  decide +kernel

def subtree002 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree002_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree002 = true := by
  decide +kernel

def subtree003 : Certificate :=
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  .empty
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree003_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree003 = true := by
  decide +kernel

def subtree004 : Certificate :=
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (3072 / 8192)
  .empty
  (.splitM (5120 / 8192)
  .empty
  (.splitS (3584 / 8192)
  .empty
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (3584 / 8192)
  .empty
  (.splitM (5632 / 8192)
  .empty
  (.splitS (3840 / 8192)
  .empty
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .empty
  .removal)))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree004_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree004 = true := by
  decide +kernel

def subtree005 : Certificate :=
  (.splitZ (3072 / 8192)
  (.splitR (3072 / 8192)
  .empty
  (.splitM (7168 / 8192)
  .empty
  (.splitS (2560 / 8192)
  .empty
  .energy)))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree005_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree005 = true := by
  decide +kernel

def subtree006 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree006_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree006 = true := by
  decide +kernel

def subtree007 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .empty
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree007_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree007 = true := by
  decide +kernel

end FrameUniformCertificate
