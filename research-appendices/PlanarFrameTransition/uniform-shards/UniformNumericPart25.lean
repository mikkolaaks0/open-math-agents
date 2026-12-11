import UniformNumericDefs

namespace FrameUniformCertificate

def subtree200 : Certificate :=
  (.splitS (5248 / 8192)
  (.splitZ (5248 / 8192)
  (.splitR (2688 / 8192)
  (.splitM (4992 / 8192)
  (.splitS (5184 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (4992 / 8192)
  (.splitS (5184 / 8192)
  .removal
  (.splitZ (5184 / 8192)
  .energy
  .removal))
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree200_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4864 / 8192, 5120 / 8192⟩ subtree200 = true := by
  decide +kernel

def subtree201 : Certificate :=
  (.splitM (4864 / 8192)
  (.splitS (5248 / 8192)
  .removal
  (.splitZ (5248 / 8192)
  (.splitR (2944 / 8192)
  (.splitM (4736 / 8192)
  .empty
  (.splitS (5312 / 8192)
  .removal
  (.splitZ (5184 / 8192)
  .empty
  .removal)))
  .removal)
  .removal))
  (.splitS (5248 / 8192)
  (.splitZ (5248 / 8192)
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  (.splitS (5184 / 8192)
  .removal
  .removal)
  (.splitS (5184 / 8192)
  .removal
  .energy))
  .removal)
  .removal)
  (.splitZ (5248 / 8192)
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  (.splitS (5312 / 8192)
  (.splitZ (5184 / 8192)
  .energy
  .removal)
  .energy)
  .energy)
  (.splitM (4992 / 8192)
  .removal
  .energy))
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  .removal
  .energy)
  .removal))))

set_option maxHeartbeats 1500000 in
theorem subtree201_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2816 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree201 = true := by
  decide +kernel

def subtree202 : Certificate :=
  .removal

set_option maxHeartbeats 1500000 in
theorem subtree202_valid : check ⟨5120 / 8192, 5376 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree202 = true := by
  decide +kernel

def subtree203 : Certificate :=
  (.splitR (2816 / 8192)
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  (.splitZ (5248 / 8192)
  .empty
  (.splitR (2688 / 8192)
  .energy
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  (.splitZ (5312 / 8192)
  .empty
  .removal)
  .energy)
  .energy)))
  .energy)
  .energy)
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  (.splitZ (5248 / 8192)
  .energy
  (.splitR (2944 / 8192)
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  .removal
  .energy)
  (.splitS (5440 / 8192)
  .removal
  .energy))
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree203_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree203 = true := by
  decide +kernel

def subtree204 : Certificate :=
  (.splitR (2816 / 8192)
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  (.splitZ (5504 / 8192)
  (.splitR (2688 / 8192)
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  .removal
  .energy)
  .energy)
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  .removal
  .removal)
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  .removal
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree204_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree204 = true := by
  decide +kernel

def subtree205 : Certificate :=
  (.splitR (2560 / 8192)
  (.splitM (4608 / 8192)
  (.splitS (5376 / 8192)
  .empty
  (.splitZ (5888 / 8192)
  (.splitR (2304 / 8192)
  .energy
  .removal)
  .empty))
  .energy)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree205_valid : check ⟨5120 / 8192, 5632 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree205 = true := by
  decide +kernel

def subtree206 : Certificate :=
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  (.splitZ (5376 / 8192)
  .empty
  (.splitR (2304 / 8192)
  .energy
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  (.splitZ (5504 / 8192)
  .empty
  (.splitR (2432 / 8192)
  .empty
  (.splitM (4224 / 8192)
  .empty
  (.splitS (5696 / 8192)
  (.splitZ (5568 / 8192)
  .empty
  (.splitR (2496 / 8192)
  .energy
  .removal))
  .energy))))
  .energy)
  .energy)))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree206_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree206 = true := by
  decide +kernel

def subtree207 : Certificate :=
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  (.splitZ (5376 / 8192)
  .energy
  (.splitR (2816 / 8192)
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  (.splitZ (5504 / 8192)
  .empty
  (.splitR (2688 / 8192)
  (.splitM (4224 / 8192)
  .empty
  (.splitS (5696 / 8192)
  (.splitZ (5568 / 8192)
  .empty
  .removal)
  .energy))
  .empty))
  .energy)
  (.splitS (5760 / 8192)
  (.splitZ (5504 / 8192)
  .energy
  (.splitR (2688 / 8192)
  .energy
  .energy))
  .energy))
  .empty))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree207_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree207 = true := by
  decide +kernel

end FrameUniformCertificate
