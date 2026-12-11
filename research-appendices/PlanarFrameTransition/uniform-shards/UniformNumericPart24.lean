import UniformNumericDefs

namespace FrameUniformCertificate

def subtree192 : Certificate :=
  (.splitS (5504 / 8192)
  (.splitZ (5504 / 8192)
  (.splitR (2432 / 8192)
  .energy
  (.splitM (4480 / 8192)
  .empty
  (.splitS (5440 / 8192)
  .empty
  (.splitZ (5440 / 8192)
  .empty
  (.splitR (2496 / 8192)
  .energy
  (.splitM (4544 / 8192)
  .removal
  (.splitS (5472 / 8192)
  .energy
  .energy)))))))
  .energy)
  (.splitZ (5504 / 8192)
  .energy
  (.splitR (2432 / 8192)
  (.splitM (4480 / 8192)
  (.splitS (5568 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (4480 / 8192)
  (.splitS (5568 / 8192)
  (.splitZ (5568 / 8192)
  (.splitR (2496 / 8192)
  .energy
  .removal)
  .energy)
  (.splitZ (5568 / 8192)
  .energy
  (.splitR (2496 / 8192)
  (.splitM (4416 / 8192)
  .removal
  .energy)
  .removal)))
  .energy))))

set_option maxHeartbeats 1500000 in
theorem subtree192_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4352 / 8192, 4608 / 8192⟩ subtree192 = true := by
  decide +kernel

def subtree193 : Certificate :=
  (.splitS (5376 / 8192)
  (.splitZ (5376 / 8192)
  (.splitR (2304 / 8192)
  .energy
  (.splitM (4864 / 8192)
  (.splitS (5248 / 8192)
  .empty
  (.splitZ (5248 / 8192)
  .empty
  (.splitR (2432 / 8192)
  .energy
  .energy)))
  (.splitS (5248 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitZ (5376 / 8192)
  .energy
  (.splitR (2304 / 8192)
  .energy
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  (.splitZ (5504 / 8192)
  (.splitR (2432 / 8192)
  .energy
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))))

set_option maxHeartbeats 1500000 in
theorem subtree193_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree193 = true := by
  decide +kernel

def subtree194 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree194_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree194 = true := by
  decide +kernel

def subtree195 : Certificate :=
  (.splitR (2816 / 8192)
  .empty
  .empty)

set_option maxHeartbeats 1500000 in
theorem subtree195_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree195 = true := by
  decide +kernel

def subtree196 : Certificate :=
  (.splitS (5504 / 8192)
  .empty
  (.splitZ (5504 / 8192)
  .empty
  (.splitR (2688 / 8192)
  (.splitM (4224 / 8192)
  .empty
  (.splitS (5568 / 8192)
  .empty
  .removal))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree196_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4352 / 8192⟩ subtree196 = true := by
  decide +kernel

def subtree197 : Certificate :=
  (.splitS (5504 / 8192)
  (.splitZ (5504 / 8192)
  (.splitR (2688 / 8192)
  (.splitM (4480 / 8192)
  .empty
  (.splitS (5440 / 8192)
  .removal
  (.splitZ (5440 / 8192)
  (.splitR (2624 / 8192)
  .empty
  .removal)
  .removal)))
  .removal)
  .removal)
  (.splitZ (5504 / 8192)
  (.splitR (2688 / 8192)
  (.splitM (4480 / 8192)
  .empty
  (.splitS (5568 / 8192)
  (.splitZ (5440 / 8192)
  .energy
  (.splitR (2624 / 8192)
  .energy
  .removal))
  .energy))
  (.splitM (4480 / 8192)
  .empty
  (.splitS (5568 / 8192)
  .removal
  .energy)))
  (.splitR (2688 / 8192)
  (.splitM (4480 / 8192)
  (.splitS (5568 / 8192)
  .removal
  .removal)
  (.splitS (5568 / 8192)
  .removal
  .energy))
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree197_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4352 / 8192, 4608 / 8192⟩ subtree197 = true := by
  decide +kernel

def subtree198 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree198_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2816 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree198 = true := by
  decide +kernel

def subtree199 : Certificate :=
  (.splitS (5248 / 8192)
  .empty
  (.splitZ (5248 / 8192)
  .empty
  (.splitR (2688 / 8192)
  (.splitM (4736 / 8192)
  (.splitS (5312 / 8192)
  .empty
  (.splitZ (5312 / 8192)
  .empty
  (.splitR (2624 / 8192)
  .energy
  .removal)))
  (.splitS (5312 / 8192)
  .energy
  (.splitZ (5312 / 8192)
  .energy
  (.splitR (2624 / 8192)
  .energy
  .energy))))
  (.splitM (4736 / 8192)
  (.splitS (5312 / 8192)
  .empty
  .removal)
  (.splitS (5312 / 8192)
  .removal
  (.splitZ (5312 / 8192)
  (.splitR (2752 / 8192)
  .energy
  .removal)
  .removal))))))

set_option maxHeartbeats 1500000 in
theorem subtree199_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 4864 / 8192⟩ subtree199 = true := by
  decide +kernel

end FrameUniformCertificate
