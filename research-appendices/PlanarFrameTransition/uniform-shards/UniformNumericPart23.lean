import UniformNumericDefs

namespace FrameUniformCertificate

def subtree184 : Certificate :=
  (.splitR (3072 / 8192)
  (.splitM (5120 / 8192)
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (5632 / 8192)
  (.splitR (2560 / 8192)
  .empty
  .removal)
  .empty))
  .energy)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree184_valid : check ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree184 = true := by
  decide +kernel

def subtree185 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (2560 / 8192)
  .empty
  (.splitM (4608 / 8192)
  .empty
  (.splitS (5376 / 8192)
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (2816 / 8192)
  .energy
  (.splitM (4864 / 8192)
  .empty
  (.splitS (5248 / 8192)
  (.splitZ (4992 / 8192)
  .empty
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  .empty
  (.splitS (5184 / 8192)
  (.splitZ (5056 / 8192)
  .empty
  .removal)
  .energy))
  (.splitM (4992 / 8192)
  (.splitS (5184 / 8192)
  .removal
  .removal)
  (.splitS (5184 / 8192)
  .removal
  (.splitZ (5056 / 8192)
  .energy
  .removal)))))
  .energy))))
  .energy))))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree185_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree185 = true := by
  decide +kernel

def subtree186 : Certificate :=
  (.splitS (5632 / 8192)
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (3584 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (5376 / 8192)
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (3328 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (5248 / 8192)
  (.splitZ (4992 / 8192)
  (.splitR (3200 / 8192)
  .empty
  .empty)
  .removal)
  .energy))
  .empty))
  .energy))
  .empty))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree186_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree186 = true := by
  decide +kernel

def subtree187 : Certificate :=
  (.splitS (5632 / 8192)
  (.splitZ (4608 / 8192)
  .energy
  (.splitR (3584 / 8192)
  (.splitM (5632 / 8192)
  (.splitS (5376 / 8192)
  (.splitZ (4864 / 8192)
  .energy
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (5248 / 8192)
  (.splitZ (4992 / 8192)
  (.splitR (3200 / 8192)
  .energy
  .removal)
  (.splitR (3200 / 8192)
  .removal
  .removal))
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree187_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree187 = true := by
  decide +kernel

def subtree188 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree188_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree188 = true := by
  decide +kernel

def subtree189 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree189_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree189 = true := by
  decide +kernel

def subtree190 : Certificate :=
  (.splitM (4352 / 8192)
  .empty
  (.splitS (5504 / 8192)
  .empty
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree190_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2304 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree190 = true := by
  decide +kernel

def subtree191 : Certificate :=
  (.splitS (5504 / 8192)
  .empty
  (.splitZ (5504 / 8192)
  .empty
  (.splitR (2432 / 8192)
  .empty
  (.splitM (4224 / 8192)
  .empty
  (.splitS (5568 / 8192)
  .empty
  (.splitZ (5568 / 8192)
  .empty
  .removal))))))

set_option maxHeartbeats 1500000 in
theorem subtree191_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ subtree191 = true := by
  decide +kernel

end FrameUniformCertificate
