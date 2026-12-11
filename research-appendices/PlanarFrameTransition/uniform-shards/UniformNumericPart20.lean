import UniformNumericDefs

namespace FrameUniformCertificate

def subtree160 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree160_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree160 = true := by
  decide +kernel

def subtree161 : Certificate :=
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (2560 / 8192)
  .empty
  (.splitM (4608 / 8192)
  .empty
  (.splitS (4864 / 8192)
  .empty
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (2816 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (4992 / 8192)
  .empty
  (.splitZ (4992 / 8192)
  .empty
  (.splitR (2688 / 8192)
  .empty
  (.splitM (4992 / 8192)
  .empty
  (.splitS (5056 / 8192)
  .empty
  .energy))))))
  (.splitM (4864 / 8192)
  .empty
  (.splitS (4992 / 8192)
  .empty
  (.splitZ (4992 / 8192)
  .empty
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  .empty
  (.splitS (5056 / 8192)
  .empty
  (.splitZ (5056 / 8192)
  .empty
  .removal)))
  .removal)))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree161_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree161 = true := by
  decide +kernel

def subtree162 : Certificate :=
  (.splitZ (4608 / 8192)
  (.splitR (2560 / 8192)
  .energy
  (.splitM (5632 / 8192)
  .empty
  (.splitS (4352 / 8192)
  .empty
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (2816 / 8192)
  .energy
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .empty
  .energy)
  .energy))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree162_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree162 = true := by
  decide +kernel

def subtree163 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree163_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree163 = true := by
  decide +kernel

def subtree164 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  .energy
  (.splitZ (4864 / 8192)
  .energy
  (.splitR (2304 / 8192)
  .energy
  (.splitM (5376 / 8192)
  .energy
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree164_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 2560 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree164 = true := by
  decide +kernel

def subtree165 : Certificate :=
  (.splitZ (4864 / 8192)
  (.splitR (2816 / 8192)
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4736 / 8192)
  .empty
  .energy))
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4736 / 8192)
  .energy
  (.splitZ (4736 / 8192)
  .energy
  (.splitR (2944 / 8192)
  .energy
  (.splitM (5504 / 8192)
  (.splitS (4800 / 8192)
  .empty
  (.splitZ (4800 / 8192)
  .empty
  .removal))
  .energy))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree165_valid : check ⟨4608 / 8192, 4864 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree165 = true := by
  decide +kernel

def subtree166 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree166_valid : check ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 4864 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree166 = true := by
  decide +kernel

def subtree167 : Certificate :=
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  .energy
  (.splitZ (4992 / 8192)
  .energy
  (.splitR (2688 / 8192)
  .energy
  (.splitM (5248 / 8192)
  .energy
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree167_valid : check ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 2816 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree167 = true := by
  decide +kernel

end FrameUniformCertificate
