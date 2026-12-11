import UniformNumericDefs

namespace FrameUniformCertificate

def subtree088 : Certificate :=
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  (.splitZ (6912 / 8192)
  .empty
  (.splitR (256 / 8192)
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  .energy))
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  .energy))))))

set_option maxHeartbeats 1500000 in
theorem subtree088_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree088 = true := by
  decide +kernel

def subtree089 : Certificate :=
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  (.splitZ (6912 / 8192)
  .empty
  (.splitR (768 / 8192)
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  .energy))
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  (.splitZ (7040 / 8192)
  .empty
  (.splitR (896 / 8192)
  (.splitM (1920 / 8192)
  .empty
  (.splitS (7104 / 8192)
  .empty
  .energy))
  (.splitM (1920 / 8192)
  (.splitS (7104 / 8192)
  .empty
  .energy)
  (.splitS (7104 / 8192)
  .energy
  .energy))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree089_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree089 = true := by
  decide +kernel

def subtree090 : Certificate :=
  (.splitM (1024 / 8192)
  .empty
  (.splitS (6656 / 8192)
  .empty
  (.splitZ (6656 / 8192)
  .empty
  (.splitR (1536 / 8192)
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  (.splitZ (6912 / 8192)
  .empty
  (.splitR (1280 / 8192)
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  (.splitZ (7040 / 8192)
  .empty
  (.splitR (1152 / 8192)
  (.splitM (1920 / 8192)
  (.splitS (7104 / 8192)
  .empty
  .energy)
  (.splitS (7104 / 8192)
  .energy
  .energy))
  .empty))))
  .empty))))
  .empty))))

set_option maxHeartbeats 1500000 in
theorem subtree090_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree090 = true := by
  decide +kernel

def subtree091 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree091_valid : check ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree091 = true := by
  decide +kernel

def subtree092 : Certificate :=
  (.splitR (1024 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree092_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree092 = true := by
  decide +kernel

def subtree093 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree093_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩ subtree093 = true := by
  decide +kernel

def subtree094 : Certificate :=
  (.splitS (7424 / 8192)
  .empty
  (.splitZ (7424 / 8192)
  .empty
  (.splitR (256 / 8192)
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  (.splitZ (7552 / 8192)
  .empty
  (.splitR (128 / 8192)
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  .energy))
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  .energy))))))
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  (.splitZ (7552 / 8192)
  .empty
  (.splitR (384 / 8192)
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  .energy))
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  (.splitZ (7616 / 8192)
  .empty
  (.splitR (448 / 8192)
  .energy
  (.splitM (960 / 8192)
  .empty
  (.splitS (7648 / 8192)
  .empty
  .energy)))))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree094_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree094 = true := by
  decide +kernel

def subtree095 : Certificate :=
  (.splitM (512 / 8192)
  .empty
  (.splitS (7424 / 8192)
  .empty
  (.splitZ (7424 / 8192)
  .empty
  (.splitR (768 / 8192)
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  (.splitZ (7552 / 8192)
  .empty
  (.splitR (640 / 8192)
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  (.splitZ (7616 / 8192)
  .empty
  (.splitR (576 / 8192)
  (.splitM (960 / 8192)
  .empty
  (.splitS (7648 / 8192)
  .empty
  .energy))
  .empty))))
  .empty))))
  .empty))))

set_option maxHeartbeats 1500000 in
theorem subtree095_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree095 = true := by
  decide +kernel

end FrameUniformCertificate
