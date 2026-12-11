import UniformNumericDefs

namespace FrameUniformCertificate

def subtree016 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  (.splitZ (1024 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .empty
  (.splitM (7168 / 8192)
  .empty
  (.splitS (2560 / 8192)
  .removal
  (.splitZ (1536 / 8192)
  .empty
  (.splitR (5632 / 8192)
  .energy
  .removal))))))
  (.splitZ (1024 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .empty
  (.splitM (7168 / 8192)
  .empty
  (.splitS (3584 / 8192)
  (.splitZ (1536 / 8192)
  .empty
  (.splitR (5632 / 8192)
  .energy
  .removal))
  .energy))))))
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  .removal
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree016_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree016 = true := by
  decide +kernel

def subtree017 : Certificate :=
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (5120 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (3584 / 8192)
  .empty
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (4608 / 8192)
  (.splitM (5632 / 8192)
  .empty
  (.splitS (3840 / 8192)
  .empty
  .removal))
  .empty))))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree017_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree017 = true := by
  decide +kernel

def subtree018 : Certificate :=
  (.splitS (2560 / 8192)
  .empty
  (.splitZ (2560 / 8192)
  .empty
  (.splitR (4608 / 8192)
  .empty
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree018_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree018 = true := by
  decide +kernel

def subtree019 : Certificate :=
  (.splitZ (2560 / 8192)
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  .empty
  (.splitS (2304 / 8192)
  .removal
  (.splitZ (2304 / 8192)
  .energy
  .removal))))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree019_valid : check ⟨2048 / 8192, 2560 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree019 = true := by
  decide +kernel

def subtree020 : Certificate :=
  (.splitZ (2560 / 8192)
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  .empty
  (.splitS (2816 / 8192)
  (.splitZ (2304 / 8192)
  .energy
  (.splitR (4864 / 8192)
  .energy
  .removal))
  .energy)))
  (.splitR (4608 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (2816 / 8192)
  .empty
  (.splitZ (2816 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .energy
  .removal)))
  (.splitS (2816 / 8192)
  (.splitZ (2816 / 8192)
  (.splitR (4352 / 8192)
  .energy
  .energy)
  .energy)
  .energy))
  (.splitM (7680 / 8192)
  (.splitS (2816 / 8192)
  .removal
  .removal)
  (.splitS (2816 / 8192)
  .removal
  (.splitZ (2816 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  .removal)))))

set_option maxHeartbeats 1500000 in
theorem subtree020_valid : check ⟨2560 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree020 = true := by
  decide +kernel

def subtree021 : Certificate :=
  (.splitM (7168 / 8192)
  .removal
  (.splitS (2560 / 8192)
  .removal
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  .removal
  (.splitS (2816 / 8192)
  .removal
  .removal))
  .removal)
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree021_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree021 = true := by
  decide +kernel

def subtree022 : Certificate :=
  .removal

set_option maxHeartbeats 1500000 in
theorem subtree022_valid : check ⟨2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree022 = true := by
  decide +kernel

def subtree023 : Certificate :=
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  .empty
  (.splitR (4608 / 8192)
  .empty
  (.splitM (6656 / 8192)
  .empty
  (.splitS (3328 / 8192)
  .removal
  .removal))))
  (.splitZ (2560 / 8192)
  .empty
  (.splitR (4608 / 8192)
  .empty
  (.splitM (6656 / 8192)
  .empty
  (.splitS (3840 / 8192)
  (.splitZ (2816 / 8192)
  .empty
  .removal)
  .energy)))))

set_option maxHeartbeats 1500000 in
theorem subtree023_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree023 = true := by
  decide +kernel

end FrameUniformCertificate
