import UniformNumericDefs

namespace FrameUniformCertificate

def subtree104 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree104_valid : check ⟨7680 / 8192, 7808 / 8192, 7808 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ subtree104 = true := by
  decide +kernel

def subtree105 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree105_valid : check ⟨7808 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ subtree105 = true := by
  decide +kernel

def subtree106 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree106_valid : check ⟨7680 / 8192, 7936 / 8192, 7936 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree106 = true := by
  decide +kernel

def subtree107 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree107_valid : check ⟨7936 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree107 = true := by
  decide +kernel

def subtree108 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree108_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree108 = true := by
  decide +kernel

def subtree109 : Certificate :=
  (.splitZ (7424 / 8192)
  (.splitR (256 / 8192)
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  .energy))
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  (.splitZ (7296 / 8192)
  .empty
  (.splitR (384 / 8192)
  .energy
  .energy)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree109_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree109 = true := by
  decide +kernel

def subtree110 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree110_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7424 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree110 = true := by
  decide +kernel

def subtree111 : Certificate :=
  (.splitM (1280 / 8192)
  (.splitS (7552 / 8192)
  .energy
  (.splitZ (7552 / 8192)
  .energy
  (.splitR (128 / 8192)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  .energy
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree111_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 256 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree111 = true := by
  decide +kernel

end FrameUniformCertificate
