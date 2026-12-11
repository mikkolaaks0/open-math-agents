import UniformNumericDefs

namespace FrameUniformCertificate

def subtree056 : Certificate :=
  (.splitM (3072 / 8192)
  .empty
  (.splitS (5632 / 8192)
  .empty
  (.splitZ (5632 / 8192)
  .empty
  (.splitR (512 / 8192)
  .energy
  (.splitM (3584 / 8192)
  .empty
  (.splitS (5888 / 8192)
  .empty
  .energy))))))

set_option maxHeartbeats 1500000 in
theorem subtree056_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree056 = true := by
  decide +kernel

def subtree057 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree057_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree057 = true := by
  decide +kernel

def subtree058 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree058_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree058 = true := by
  decide +kernel

def subtree059 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree059_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree059 = true := by
  decide +kernel

def subtree060 : Certificate :=
  (.splitM (3584 / 8192)
  .empty
  (.splitS (5888 / 8192)
  .empty
  (.splitZ (5888 / 8192)
  .empty
  (.splitR (1280 / 8192)
  .energy
  (.splitM (3840 / 8192)
  (.splitS (6016 / 8192)
  .empty
  .energy)
  .energy)))))

set_option maxHeartbeats 1500000 in
theorem subtree060_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 1536 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree060 = true := by
  decide +kernel

def subtree061 : Certificate :=
  (.splitS (5888 / 8192)
  .empty
  (.splitZ (5888 / 8192)
  .empty
  (.splitR (1792 / 8192)
  .empty
  (.splitM (3328 / 8192)
  .empty
  (.splitS (6016 / 8192)
  .empty
  (.splitZ (6016 / 8192)
  .empty
  (.splitR (1920 / 8192)
  .empty
  (.splitM (3456 / 8192)
  .empty
  (.splitS (6080 / 8192)
  .empty
  (.splitZ (6080 / 8192)
  .empty
  (.splitR (1984 / 8192)
  .empty
  (.splitM (3520 / 8192)
  .empty
  (.splitS (6112 / 8192)
  .empty
  .energy)))))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree061_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree061 = true := by
  decide +kernel

def subtree062 : Certificate :=
  (.splitZ (5888 / 8192)
  (.splitR (1792 / 8192)
  .empty
  (.splitM (3840 / 8192)
  .empty
  (.splitS (5760 / 8192)
  .empty
  .energy)))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree062_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree062 = true := by
  decide +kernel

def subtree063 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree063_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 5888 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree063 = true := by
  decide +kernel

end FrameUniformCertificate
