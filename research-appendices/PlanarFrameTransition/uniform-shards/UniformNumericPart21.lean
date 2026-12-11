import UniformNumericDefs

namespace FrameUniformCertificate

def subtree168 : Certificate :=
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  (.splitZ (4992 / 8192)
  (.splitR (2944 / 8192)
  (.splitM (5248 / 8192)
  .empty
  (.splitS (4928 / 8192)
  .energy
  .energy))
  (.splitM (5248 / 8192)
  (.splitS (4928 / 8192)
  .empty
  .removal)
  (.splitS (4928 / 8192)
  .removal
  (.splitZ (4928 / 8192)
  .energy
  .removal))))
  .removal)
  (.splitZ (4992 / 8192)
  (.splitR (2944 / 8192)
  .energy
  (.splitM (5248 / 8192)
  (.splitS (5056 / 8192)
  (.splitZ (4928 / 8192)
  .empty
  .removal)
  .energy)
  .energy))
  (.splitR (2944 / 8192)
  (.splitM (5248 / 8192)
  (.splitS (5056 / 8192)
  .removal
  .energy)
  .energy)
  (.splitM (5248 / 8192)
  .removal
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree168_valid : check ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2816 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree168 = true := by
  decide +kernel

def subtree169 : Certificate :=
  (.splitS (4864 / 8192)
  (.splitZ (4864 / 8192)
  (.splitR (2816 / 8192)
  .energy
  .energy)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree169_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree169 = true := by
  decide +kernel

def subtree170 : Certificate :=
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (3584 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (4864 / 8192)
  .empty
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (3328 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (4992 / 8192)
  .empty
  (.splitZ (4992 / 8192)
  .removal
  .removal)))
  .empty))))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree170_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree170 = true := by
  decide +kernel

def subtree171 : Certificate :=
  (.splitS (4352 / 8192)
  .empty
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3328 / 8192)
  .empty
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4480 / 8192)
  .empty
  (.splitZ (4480 / 8192)
  .empty
  .removal))))))

set_option maxHeartbeats 1500000 in
theorem subtree171_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree171 = true := by
  decide +kernel

def subtree172 : Certificate :=
  (.splitZ (4352 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5888 / 8192)
  .empty
  (.splitS (4224 / 8192)
  .empty
  .energy))
  (.splitM (5888 / 8192)
  .empty
  (.splitS (4224 / 8192)
  .empty
  (.splitZ (4224 / 8192)
  .empty
  (.splitR (3456 / 8192)
  (.splitM (6016 / 8192)
  .empty
  (.splitS (4288 / 8192)
  .empty
  .energy))
  .removal)))))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree172_valid : check ⟨4096 / 8192, 4352 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree172 = true := by
  decide +kernel

def subtree173 : Certificate :=
  (.splitR (3328 / 8192)
  .energy
  (.splitM (5888 / 8192)
  .empty
  (.splitS (4480 / 8192)
  (.splitZ (4224 / 8192)
  .empty
  (.splitR (3456 / 8192)
  .energy
  (.splitM (6016 / 8192)
  .removal
  (.splitS (4416 / 8192)
  .removal
  .energy))))
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree173_valid : check ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4352 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree173 = true := by
  decide +kernel

def subtree174 : Certificate :=
  (.splitR (3328 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .empty
  (.splitZ (4480 / 8192)
  .empty
  (.splitR (3200 / 8192)
  (.splitM (5760 / 8192)
  .empty
  (.splitS (4544 / 8192)
  .energy
  .energy))
  (.splitM (5760 / 8192)
  .removal
  (.splitS (4544 / 8192)
  .removal
  .energy)))))
  (.splitS (4480 / 8192)
  (.splitZ (4480 / 8192)
  (.splitR (3200 / 8192)
  .energy
  (.splitM (6016 / 8192)
  (.splitS (4416 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy))
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .removal
  (.splitZ (4480 / 8192)
  (.splitR (3456 / 8192)
  (.splitM (5760 / 8192)
  .empty
  (.splitS (4544 / 8192)
  .removal
  .energy))
  .removal)
  .removal))
  (.splitS (4480 / 8192)
  .removal
  (.splitZ (4480 / 8192)
  (.splitR (3456 / 8192)
  .energy
  .removal)
  .removal))))

set_option maxHeartbeats 1500000 in
theorem subtree174_valid : check ⟨4352 / 8192, 4608 / 8192, 4352 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree174 = true := by
  decide +kernel

def subtree175 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4352 / 8192)
  .empty
  (.splitZ (4352 / 8192)
  .empty
  .removal))
  (.splitS (4352 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  .removal
  (.splitS (4224 / 8192)
  .removal
  .removal))
  .removal)
  .removal)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .removal
  (.splitZ (4224 / 8192)
  .empty
  .removal))
  (.splitS (4480 / 8192)
  (.splitZ (4224 / 8192)
  (.splitR (3712 / 8192)
  .energy
  .removal)
  .removal)
  (.splitZ (4224 / 8192)
  .energy
  .removal)))
  .removal)
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree175_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree175 = true := by
  decide +kernel

end FrameUniformCertificate
