import UniformNumericDefs

namespace FrameUniformCertificate

def subtree096 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree096_valid : check ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree096 = true := by
  decide +kernel

def subtree097 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree097_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree097 = true := by
  decide +kernel

def subtree098 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree098_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩ subtree098 = true := by
  decide +kernel

def subtree099 : Certificate :=
  (.splitM (768 / 8192)
  (.splitS (7808 / 8192)
  (.splitZ (7808 / 8192)
  (.splitR (128 / 8192)
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  .energy))
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7808 / 8192)
  .energy
  (.splitR (128 / 8192)
  .energy
  (.splitM (640 / 8192)
  .empty
  (.splitS (7872 / 8192)
  (.splitZ (7872 / 8192)
  (.splitR (192 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))))
  (.splitS (7808 / 8192)
  (.splitZ (7808 / 8192)
  (.splitR (128 / 8192)
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree099_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192⟩ subtree099 = true := by
  decide +kernel

def subtree100 : Certificate :=
  (.splitZ (7808 / 8192)
  (.splitR (384 / 8192)
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  (.splitZ (7744 / 8192)
  .empty
  (.splitR (320 / 8192)
  (.splitM (704 / 8192)
  .empty
  (.splitS (7776 / 8192)
  .empty
  .energy))
  (.splitM (704 / 8192)
  .empty
  (.splitS (7776 / 8192)
  .empty
  .energy))))))
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  (.splitZ (7744 / 8192)
  .empty
  (.splitR (448 / 8192)
  (.splitM (704 / 8192)
  .empty
  (.splitS (7776 / 8192)
  .empty
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree100_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩ subtree100 = true := by
  decide +kernel

def subtree101 : Certificate :=
  (.splitZ (7808 / 8192)
  .energy
  (.splitR (384 / 8192)
  (.splitM (640 / 8192)
  .empty
  (.splitS (7872 / 8192)
  (.splitZ (7872 / 8192)
  (.splitR (320 / 8192)
  (.splitM (704 / 8192)
  (.splitS (7840 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (704 / 8192)
  (.splitS (7840 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree101_valid : check ⟨7808 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩ subtree101 = true := by
  decide +kernel

def subtree102 : Certificate :=
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  (.splitZ (7744 / 8192)
  (.splitR (320 / 8192)
  .energy
  (.splitM (832 / 8192)
  .empty
  (.splitS (7712 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7744 / 8192)
  .energy
  (.splitR (320 / 8192)
  (.splitM (832 / 8192)
  .energy
  .energy)
  (.splitM (832 / 8192)
  (.splitS (7776 / 8192)
  .energy
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree102_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 384 / 8192, 768 / 8192, 1024 / 8192⟩ subtree102 = true := by
  decide +kernel

def subtree103 : Certificate :=
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  (.splitZ (7744 / 8192)
  (.splitR (448 / 8192)
  (.splitM (832 / 8192)
  .empty
  (.splitS (7712 / 8192)
  .empty
  .energy))
  (.splitM (832 / 8192)
  .empty
  (.splitS (7712 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7744 / 8192)
  .energy
  (.splitR (448 / 8192)
  (.splitM (832 / 8192)
  (.splitS (7776 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  (.splitS (7744 / 8192)
  (.splitZ (7744 / 8192)
  (.splitR (448 / 8192)
  (.splitM (960 / 8192)
  (.splitS (7712 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (960 / 8192)
  (.splitS (7712 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree103_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 384 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ subtree103 = true := by
  decide +kernel

end FrameUniformCertificate
