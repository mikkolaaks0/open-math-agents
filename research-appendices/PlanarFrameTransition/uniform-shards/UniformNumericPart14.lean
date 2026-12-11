import UniformNumericDefs

namespace FrameUniformCertificate

def subtree112 : Certificate :=
  (.splitM (1280 / 8192)
  (.splitS (7552 / 8192)
  (.splitZ (7552 / 8192)
  (.splitR (384 / 8192)
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  .energy))
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7552 / 8192)
  .energy
  (.splitR (384 / 8192)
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
  (.splitS (7552 / 8192)
  (.splitZ (7552 / 8192)
  (.splitR (384 / 8192)
  .energy
  (.splitM (1408 / 8192)
  (.splitS (7488 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree112_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree112 = true := by
  decide +kernel

def subtree113 : Certificate :=
  (.splitS (7424 / 8192)
  (.splitZ (7424 / 8192)
  (.splitR (256 / 8192)
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree113_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree113 = true := by
  decide +kernel

def subtree114 : Certificate :=
  (.splitZ (7424 / 8192)
  (.splitR (768 / 8192)
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  (.splitZ (7296 / 8192)
  .empty
  (.splitR (640 / 8192)
  (.splitM (1408 / 8192)
  .empty
  (.splitS (7360 / 8192)
  .empty
  .energy))
  (.splitM (1408 / 8192)
  .empty
  (.splitS (7360 / 8192)
  .empty
  .energy))))))
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  (.splitZ (7296 / 8192)
  .empty
  (.splitR (896 / 8192)
  (.splitM (1408 / 8192)
  .empty
  (.splitS (7360 / 8192)
  .empty
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree114_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree114 = true := by
  decide +kernel

def subtree115 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree115_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree115 = true := by
  decide +kernel

def subtree116 : Certificate :=
  (.splitZ (7552 / 8192)
  (.splitR (640 / 8192)
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  (.splitZ (7488 / 8192)
  .empty
  (.splitR (576 / 8192)
  .energy
  (.splitM (1216 / 8192)
  .empty
  (.splitS (7520 / 8192)
  .empty
  .energy))))))
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  (.splitZ (7488 / 8192)
  .empty
  (.splitR (704 / 8192)
  (.splitM (1216 / 8192)
  .empty
  (.splitS (7520 / 8192)
  .empty
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree116_valid : check ⟨7424 / 8192, 7552 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩ subtree116 = true := by
  decide +kernel

def subtree117 : Certificate :=
  (.splitZ (7552 / 8192)
  .energy
  (.splitR (640 / 8192)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  (.splitZ (7616 / 8192)
  (.splitR (576 / 8192)
  (.splitM (1088 / 8192)
  .empty
  (.splitS (7584 / 8192)
  .empty
  .energy))
  (.splitM (1088 / 8192)
  .empty
  (.splitS (7584 / 8192)
  .empty
  .energy)))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree117_valid : check ⟨7552 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩ subtree117 = true := by
  decide +kernel

def subtree118 : Certificate :=
  (.splitS (7552 / 8192)
  (.splitZ (7552 / 8192)
  (.splitR (640 / 8192)
  (.splitM (1408 / 8192)
  (.splitS (7488 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1408 / 8192)
  (.splitS (7488 / 8192)
  (.splitZ (7488 / 8192)
  (.splitR (704 / 8192)
  (.splitM (1344 / 8192)
  .empty
  (.splitS (7456 / 8192)
  .empty
  .energy))
  (.splitM (1344 / 8192)
  .empty
  (.splitS (7456 / 8192)
  .energy
  .energy)))
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree118_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1280 / 8192, 1536 / 8192⟩ subtree118 = true := by
  decide +kernel

def subtree119 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree119_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 768 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree119 = true := by
  decide +kernel

end FrameUniformCertificate
