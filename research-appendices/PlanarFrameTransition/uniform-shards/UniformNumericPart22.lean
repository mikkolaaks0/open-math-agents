import UniformNumericDefs

namespace FrameUniformCertificate

def subtree176 : Certificate :=
  .removal

set_option maxHeartbeats 1500000 in
theorem subtree176_valid : check ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree176 = true := by
  decide +kernel

def subtree177 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3328 / 8192)
  .empty
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4736 / 8192)
  (.splitZ (4480 / 8192)
  .empty
  .removal)
  (.splitZ (4480 / 8192)
  .empty
  (.splitR (3456 / 8192)
  .empty
  .removal))))))
  .energy)
  (.splitS (4864 / 8192)
  (.splitZ (4352 / 8192)
  .energy
  (.splitR (3328 / 8192)
  (.splitM (5888 / 8192)
  .energy
  .energy)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  (.splitZ (4480 / 8192)
  (.splitR (3456 / 8192)
  .energy
  .removal)
  (.splitR (3456 / 8192)
  (.splitM (5760 / 8192)
  .removal
  .energy)
  .removal))
  (.splitZ (4480 / 8192)
  .energy
  (.splitR (3456 / 8192)
  .energy
  .removal)))
  .energy)))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree177_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree177 = true := by
  decide +kernel

def subtree178 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .removal
  .empty))
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .energy
  .empty)))
  (.splitS (4864 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  (.splitZ (4224 / 8192)
  .empty
  .removal)
  .energy)
  (.splitS (4736 / 8192)
  (.splitZ (4224 / 8192)
  .energy
  (.splitR (3712 / 8192)
  .energy
  .removal))
  .energy))
  (.splitM (5888 / 8192)
  .removal
  (.splitS (4736 / 8192)
  .removal
  .energy)))
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  .removal
  .removal)
  (.splitS (4736 / 8192)
  .removal
  .energy))
  .removal))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree178_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree178 = true := by
  decide +kernel

def subtree179 : Certificate :=
  (.splitZ (4864 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (4736 / 8192)
  .empty
  (.splitZ (4736 / 8192)
  .empty
  .removal))
  (.splitS (4736 / 8192)
  (.splitZ (4736 / 8192)
  (.splitR (3200 / 8192)
  (.splitM (5504 / 8192)
  .empty
  (.splitS (4672 / 8192)
  .empty
  (.splitZ (4672 / 8192)
  .empty
  .removal)))
  .removal)
  .removal)
  (.splitZ (4736 / 8192)
  (.splitR (3200 / 8192)
  .energy
  (.splitM (5504 / 8192)
  .empty
  (.splitS (4800 / 8192)
  .removal
  .removal)))
  (.splitR (3200 / 8192)
  (.splitM (5504 / 8192)
  .removal
  (.splitS (4800 / 8192)
  .removal
  .energy))
  .removal))))
  (.splitM (5376 / 8192)
  .removal
  (.splitS (4736 / 8192)
  .removal
  .removal)))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree179_valid : check ⟨4608 / 8192, 4864 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree179 = true := by
  decide +kernel

def subtree180 : Certificate :=
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  (.splitZ (4736 / 8192)
  .empty
  (.splitR (3200 / 8192)
  (.splitM (5248 / 8192)
  .empty
  (.splitS (4928 / 8192)
  .removal
  .energy))
  .removal))
  (.splitZ (4736 / 8192)
  .empty
  (.splitR (3200 / 8192)
  .energy
  (.splitM (5248 / 8192)
  .empty
  (.splitS (5056 / 8192)
  .removal
  .energy)))))
  (.splitS (4992 / 8192)
  (.splitZ (4736 / 8192)
  .energy
  (.splitR (3200 / 8192)
  (.splitM (5504 / 8192)
  (.splitS (4928 / 8192)
  (.splitZ (4800 / 8192)
  .energy
  .removal)
  .energy)
  .energy)
  (.splitM (5504 / 8192)
  .removal
  .energy)))
  .energy))
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  .removal
  (.splitZ (4736 / 8192)
  .empty
  .removal))
  (.splitS (4992 / 8192)
  (.splitZ (4736 / 8192)
  .removal
  .removal)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree180_valid : check ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 4864 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree180 = true := by
  decide +kernel

def subtree181 : Certificate :=
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  .removal
  (.splitZ (4992 / 8192)
  (.splitR (3200 / 8192)
  (.splitM (5248 / 8192)
  .removal
  (.splitS (5056 / 8192)
  .removal
  .energy))
  .removal)
  .removal))
  (.splitS (4992 / 8192)
  .removal
  .energy))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree181_valid : check ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree181 = true := by
  decide +kernel

def subtree182 : Certificate :=
  (.splitS (4864 / 8192)
  (.splitZ (4864 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  (.splitZ (4736 / 8192)
  (.splitR (3200 / 8192)
  (.splitM (5760 / 8192)
  (.splitS (4672 / 8192)
  .energy
  .energy)
  .energy)
  .removal)
  .energy)
  .energy)
  .energy)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  .removal
  (.splitZ (4736 / 8192)
  .removal
  .removal))
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree182_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree182 = true := by
  decide +kernel

def subtree183 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  .removal
  (.splitZ (4864 / 8192)
  .removal
  .empty))
  (.splitS (4864 / 8192)
  .removal
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree183_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree183 = true := by
  decide +kernel

end FrameUniformCertificate
