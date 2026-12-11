import UniformNumericDefs

namespace FrameUniformCertificate

def subtree048 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree048_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree048 = true := by
  decide +kernel

def subtree049 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree049_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree049 = true := by
  decide +kernel

def subtree050 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree050_valid : check ⟨5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree050 = true := by
  decide +kernel

def subtree051 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree051_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree051 = true := by
  decide +kernel

def subtree052 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree052_valid : check ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree052 = true := by
  decide +kernel

def subtree053 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree053_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree053 = true := by
  decide +kernel

def subtree054 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree054_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree054 = true := by
  decide +kernel

def subtree055 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree055_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree055 = true := by
  decide +kernel

end FrameUniformCertificate
