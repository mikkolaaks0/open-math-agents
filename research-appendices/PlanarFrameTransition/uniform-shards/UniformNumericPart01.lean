import UniformNumericDefs

namespace FrameUniformCertificate

def subtree008 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (3584 / 8192)
  .empty
  (.splitM (6656 / 8192)
  .empty
  (.splitS (3328 / 8192)
  .empty
  (.splitZ (3328 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6912 / 8192)
  (.splitS (3456 / 8192)
  .empty
  (.splitZ (3456 / 8192)
  .empty
  .removal))
  (.splitS (3456 / 8192)
  .energy
  (.splitZ (3456 / 8192)
  .energy
  .removal))))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree008_valid : check ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree008 = true := by
  decide +kernel

def subtree009 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree009_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree009 = true := by
  decide +kernel

def subtree010 : Certificate :=
  (.splitM (6656 / 8192)
  (.splitS (3840 / 8192)
  .empty
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3328 / 8192)
  .energy
  (.splitM (6400 / 8192)
  (.splitS (3968 / 8192)
  .empty
  .energy)
  (.splitS (3968 / 8192)
  .energy
  .energy)))))
  (.splitS (3840 / 8192)
  .energy
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree010_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree010 = true := by
  decide +kernel

def subtree011 : Certificate :=
  (.splitS (3840 / 8192)
  (.splitZ (3840 / 8192)
  (.splitR (3840 / 8192)
  .empty
  (.splitM (6400 / 8192)
  .empty
  (.splitS (3712 / 8192)
  .empty
  .removal)))
  .removal)
  (.splitZ (3840 / 8192)
  (.splitR (3840 / 8192)
  .empty
  (.splitM (6400 / 8192)
  .empty
  (.splitS (3968 / 8192)
  (.splitZ (3712 / 8192)
  .empty
  .removal)
  (.splitZ (3712 / 8192)
  .empty
  .removal))))
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (3968 / 8192)
  .empty
  (.splitZ (3968 / 8192)
  .empty
  .removal))
  (.splitS (3968 / 8192)
  .removal
  (.splitZ (3968 / 8192)
  .energy
  .removal)))
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree011_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 6656 / 8192⟩ subtree011 = true := by
  decide +kernel

def subtree012 : Certificate :=
  (.splitS (3840 / 8192)
  (.splitZ (3840 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (6912 / 8192)
  (.splitS (3712 / 8192)
  .energy
  (.splitZ (3712 / 8192)
  .energy
  (.splitR (3712 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitM (6912 / 8192)
  (.splitS (3712 / 8192)
  .removal
  (.splitZ (3712 / 8192)
  .removal
  .removal))
  .energy))
  .removal)
  (.splitZ (3840 / 8192)
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6912 / 8192)
  (.splitS (3968 / 8192)
  (.splitZ (3712 / 8192)
  .energy
  .removal)
  .energy)
  .energy))
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6912 / 8192)
  (.splitS (3968 / 8192)
  .removal
  .energy)
  .energy))))

set_option maxHeartbeats 1500000 in
theorem subtree012_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6656 / 8192, 7168 / 8192⟩ subtree012 = true := by
  decide +kernel

def subtree013 : Certificate :=
  (.splitS (3584 / 8192)
  (.splitZ (3584 / 8192)
  (.splitR (3584 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree013_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree013 = true := by
  decide +kernel

def subtree014 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree014_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩ subtree014 = true := by
  decide +kernel

def subtree015 : Certificate :=
  (.splitZ (2048 / 8192)
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  .empty
  (.splitS (1024 / 8192)
  .empty
  (.splitZ (1024 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .empty
  .removal))))
  .removal)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree015_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree015 = true := by
  decide +kernel

end FrameUniformCertificate
