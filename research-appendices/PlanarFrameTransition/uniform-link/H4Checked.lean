import H4End
import UniformNumericRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1.H4 :=
  FrameDeletion.H4_of_checked FrameUniformCertificate.uniformCertificate
    FrameUniformCertificate.uniform_certificate_valid

example : _root_.OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1.H4 := _root_.OMA.solution
#print axioms OMA.solution
