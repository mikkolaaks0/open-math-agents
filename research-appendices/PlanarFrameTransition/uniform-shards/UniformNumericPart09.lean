import UniformNumericDefs

namespace FrameUniformCertificate

def subtree072 : Certificate :=
  (.splitS (5888 / 8192)
  .empty
  (.splitZ (5888 / 8192)
  .empty
  (.splitR (2304 / 8192)
  (.splitM (3328 / 8192)
  .empty
  (.splitS (6016 / 8192)
  .empty
  (.splitZ (6016 / 8192)
  .empty
  (.splitR (2176 / 8192)
  (.splitM (3456 / 8192)
  .empty
  (.splitS (6080 / 8192)
  .empty
  (.splitZ (6080 / 8192)
  .empty
  (.splitR (2112 / 8192)
  (.splitM (3520 / 8192)
  .empty
  (.splitS (6112 / 8192)
  .empty
  .energy))
  .empty))))
  .empty))))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree072_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree072 = true := by
  decide +kernel

def subtree073 : Certificate :=
  (.splitM (3840 / 8192)
  .empty
  (.splitS (5760 / 8192)
  .empty
  (.splitZ (5760 / 8192)
  .empty
  (.splitR (2176 / 8192)
  (.splitM (3968 / 8192)
  .empty
  (.splitS (5824 / 8192)
  .empty
  .energy))
  (.splitM (3968 / 8192)
  (.splitS (5824 / 8192)
  .empty
  (.splitZ (5824 / 8192)
  .empty
  (.splitR (2240 / 8192)
  .empty
  (.splitM (3904 / 8192)
  .empty
  (.splitS (5856 / 8192)
  .empty
  .removal)))))
  (.splitS (5824 / 8192)
  (.splitZ (5824 / 8192)
  (.splitR (2240 / 8192)
  .energy
  (.splitM (4032 / 8192)
  .empty
  (.splitS (5792 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (5824 / 8192)
  .energy
  (.splitR (2240 / 8192)
  (.splitM (4032 / 8192)
  (.splitS (5856 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (4032 / 8192)
  (.splitS (5856 / 8192)
  .removal
  .removal)
  .energy)))))))))

set_option maxHeartbeats 1500000 in
theorem subtree073_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree073 = true := by
  decide +kernel

def subtree074 : Certificate :=
  (.splitM (3840 / 8192)
  .empty
  (.splitS (5760 / 8192)
  .empty
  (.splitZ (5760 / 8192)
  .empty
  (.splitR (2432 / 8192)
  (.splitM (3968 / 8192)
  (.splitS (5824 / 8192)
  .empty
  (.splitZ (5824 / 8192)
  .empty
  .removal))
  (.splitS (5824 / 8192)
  .removal
  (.splitZ (5824 / 8192)
  (.splitR (2368 / 8192)
  .energy
  .energy)
  .removal)))
  .empty))))

set_option maxHeartbeats 1500000 in
theorem subtree074_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree074 = true := by
  decide +kernel

def subtree075 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree075_valid : check ⟨5632 / 8192, 5888 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree075 = true := by
  decide +kernel

def subtree076 : Certificate :=
  (.splitR (2304 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree076_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree076 = true := by
  decide +kernel

def subtree077 : Certificate :=
  (.splitZ (6016 / 8192)
  (.splitR (2176 / 8192)
  (.splitM (3712 / 8192)
  .empty
  (.splitS (5952 / 8192)
  .empty
  (.splitZ (5952 / 8192)
  .empty
  (.splitR (2112 / 8192)
  .energy
  (.splitM (3776 / 8192)
  (.splitS (5984 / 8192)
  .empty
  .energy)
  (.splitS (5984 / 8192)
  .energy
  .energy))))))
  (.splitM (3712 / 8192)
  .empty
  (.splitS (5952 / 8192)
  .empty
  (.splitZ (5952 / 8192)
  .empty
  (.splitR (2240 / 8192)
  (.splitM (3776 / 8192)
  .removal
  (.splitS (5984 / 8192)
  .removal
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree077_valid : check ⟨5888 / 8192, 6016 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩ subtree077 = true := by
  decide +kernel

def subtree078 : Certificate :=
  (.splitZ (6016 / 8192)
  .energy
  (.splitR (2176 / 8192)
  (.splitM (3712 / 8192)
  (.splitS (6080 / 8192)
  (.splitZ (6080 / 8192)
  (.splitR (2112 / 8192)
  (.splitM (3648 / 8192)
  .empty
  (.splitS (6048 / 8192)
  .empty
  .energy))
  (.splitM (3648 / 8192)
  .empty
  (.splitS (6048 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6080 / 8192)
  .energy
  (.splitR (2112 / 8192)
  (.splitM (3648 / 8192)
  (.splitS (6112 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  (.splitS (6080 / 8192)
  (.splitZ (6080 / 8192)
  (.splitR (2112 / 8192)
  (.splitM (3776 / 8192)
  (.splitS (6048 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (3776 / 8192)
  (.splitS (6048 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree078_valid : check ⟨6016 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩ subtree078 = true := by
  decide +kernel

def subtree079 : Certificate :=
  (.splitS (6016 / 8192)
  (.splitZ (6016 / 8192)
  (.splitR (2176 / 8192)
  (.splitM (3968 / 8192)
  (.splitS (5952 / 8192)
  (.splitZ (5952 / 8192)
  (.splitR (2112 / 8192)
  .energy
  (.splitM (3904 / 8192)
  (.splitS (5920 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (3968 / 8192)
  (.splitS (5952 / 8192)
  (.splitZ (5952 / 8192)
  (.splitR (2240 / 8192)
  (.splitM (3904 / 8192)
  (.splitS (5920 / 8192)
  .empty
  (.splitZ (5920 / 8192)
  .empty
  .removal))
  (.splitS (5920 / 8192)
  .energy
  .energy))
  .removal)
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree079_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3840 / 8192, 4096 / 8192⟩ subtree079 = true := by
  decide +kernel

end FrameUniformCertificate
