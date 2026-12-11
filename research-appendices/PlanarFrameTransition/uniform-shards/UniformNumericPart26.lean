import UniformNumericDefs

namespace FrameUniformCertificate

def subtree208 : Certificate :=
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  (.splitZ (5760 / 8192)
  (.splitR (2176 / 8192)
  .energy
  (.splitM (4224 / 8192)
  (.splitS (5696 / 8192)
  .empty
  .energy)
  (.splitS (5696 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitZ (5760 / 8192)
  .energy
  (.splitR (2176 / 8192)
  .energy
  .energy)))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree208_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2304 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree208 = true := by
  decide +kernel

def subtree209 : Certificate :=
  (.splitZ (5760 / 8192)
  (.splitR (2432 / 8192)
  (.splitM (4224 / 8192)
  (.splitS (5696 / 8192)
  .empty
  (.splitZ (5696 / 8192)
  .empty
  (.splitR (2368 / 8192)
  (.splitM (4160 / 8192)
  .empty
  (.splitS (5728 / 8192)
  .energy
  .energy))
  .removal)))
  (.splitS (5696 / 8192)
  (.splitZ (5696 / 8192)
  (.splitR (2368 / 8192)
  .energy
  (.splitM (4288 / 8192)
  (.splitS (5664 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy))
  (.splitM (4224 / 8192)
  (.splitS (5696 / 8192)
  .empty
  (.splitZ (5696 / 8192)
  (.splitR (2496 / 8192)
  .empty
  .empty)
  .removal))
  (.splitS (5696 / 8192)
  .removal
  (.splitZ (5696 / 8192)
  (.splitR (2496 / 8192)
  (.splitM (4288 / 8192)
  (.splitS (5728 / 8192)
  .removal
  .energy)
  .energy)
  .removal)
  .removal))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree209_valid : check ⟨5632 / 8192, 5760 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ subtree209 = true := by
  decide +kernel

def subtree210 : Certificate :=
  (.splitZ (5760 / 8192)
  (.splitR (2432 / 8192)
  .energy
  .energy)
  (.splitR (2432 / 8192)
  (.splitM (4224 / 8192)
  (.splitS (5824 / 8192)
  (.splitZ (5824 / 8192)
  (.splitR (2368 / 8192)
  (.splitM (4160 / 8192)
  (.splitS (5792 / 8192)
  .removal
  .energy)
  .energy)
  .removal)
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree210_valid : check ⟨5760 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ subtree210 = true := by
  decide +kernel

def subtree211 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree211_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4352 / 8192, 4608 / 8192⟩ subtree211 = true := by
  decide +kernel

def subtree212 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree212_valid : check ⟨5632 / 8192, 5888 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree212 = true := by
  decide +kernel

def subtree213 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree213_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree213 = true := by
  decide +kernel

def subtree214 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree214_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree214 = true := by
  decide +kernel

def subtree215 : Certificate :=
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  (.splitZ (5888 / 8192)
  (.splitR (2816 / 8192)
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  .removal
  .energy)
  (.splitS (5760 / 8192)
  (.splitZ (5760 / 8192)
  (.splitR (2688 / 8192)
  .energy
  .empty)
  .energy)
  .energy))
  .empty)
  .empty)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree215_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree215 = true := by
  decide +kernel

end FrameUniformCertificate
