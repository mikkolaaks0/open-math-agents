import UniformNumericDefs

namespace FrameUniformCertificate

def subtree128 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree128_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree128 = true := by
  decide +kernel

def subtree129 : Certificate :=
  (.splitM (2560 / 8192)
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (256 / 8192)
  .energy
  .energy)
  .energy)
  (.splitZ (6912 / 8192)
  .energy
  (.splitR (256 / 8192)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  .energy
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree129_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 512 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree129 = true := by
  decide +kernel

def subtree130 : Certificate :=
  (.splitM (2560 / 8192)
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (768 / 8192)
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  .energy))
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6912 / 8192)
  .energy
  (.splitR (768 / 8192)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  (.splitZ (7040 / 8192)
  (.splitR (896 / 8192)
  .energy
  (.splitM (2176 / 8192)
  (.splitS (6976 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))))
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (768 / 8192)
  .energy
  (.splitM (2816 / 8192)
  .energy
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree130_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree130 = true := by
  decide +kernel

def subtree131 : Certificate :=
  (.splitS (6656 / 8192)
  (.splitZ (6656 / 8192)
  (.splitR (512 / 8192)
  (.splitM (3584 / 8192)
  (.splitS (6400 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (3584 / 8192)
  (.splitS (6400 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree131_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree131 = true := by
  decide +kernel

def subtree132 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree132_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ subtree132 = true := by
  decide +kernel

def subtree133 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree133_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ subtree133 = true := by
  decide +kernel

def subtree134 : Certificate :=
  (.splitZ (6400 / 8192)
  .empty
  (.splitR (1280 / 8192)
  (.splitM (2816 / 8192)
  .empty
  (.splitS (6528 / 8192)
  .energy
  .energy))
  (.splitM (2816 / 8192)
  (.splitS (6528 / 8192)
  .empty
  (.splitZ (6528 / 8192)
  .empty
  (.splitR (1408 / 8192)
  (.splitM (2688 / 8192)
  .empty
  (.splitS (6592 / 8192)
  .empty
  .energy))
  (.splitM (2688 / 8192)
  .empty
  (.splitS (6592 / 8192)
  .empty
  .energy)))))
  (.splitS (6528 / 8192)
  (.splitZ (6528 / 8192)
  (.splitR (1408 / 8192)
  .energy
  (.splitM (2944 / 8192)
  .empty
  (.splitS (6464 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6528 / 8192)
  .energy
  (.splitR (1408 / 8192)
  (.splitM (2944 / 8192)
  (.splitS (6592 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (2944 / 8192)
  (.splitS (6592 / 8192)
  .energy
  .energy)
  .energy)))))))

set_option maxHeartbeats 1500000 in
theorem subtree134_valid : check ⟨6400 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ subtree134 = true := by
  decide +kernel

def subtree135 : Certificate :=
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  (.splitZ (6400 / 8192)
  .empty
  (.splitR (1792 / 8192)
  (.splitM (2816 / 8192)
  (.splitS (6528 / 8192)
  .empty
  (.splitZ (6528 / 8192)
  .empty
  (.splitR (1664 / 8192)
  (.splitM (2688 / 8192)
  .empty
  (.splitS (6592 / 8192)
  .empty
  .energy))
  .empty)))
  (.splitS (6528 / 8192)
  (.splitZ (6528 / 8192)
  (.splitR (1664 / 8192)
  (.splitM (2944 / 8192)
  .empty
  (.splitS (6464 / 8192)
  .empty
  .energy))
  (.splitM (2944 / 8192)
  .empty
  (.splitS (6464 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6528 / 8192)
  .energy
  (.splitR (1664 / 8192)
  (.splitM (2944 / 8192)
  (.splitS (6592 / 8192)
  .energy
  .energy)
  .energy)
  .energy))))
  .empty))))

set_option maxHeartbeats 1500000 in
theorem subtree135_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree135 = true := by
  decide +kernel

end FrameUniformCertificate
