import Finish
import TriangleCertifiedUpper

theorem OMA.solution : type_of% @OMA.S_oeis_a331012.main :=
  HeronProof.from_upper TriangleRecords.record_upper

#print axioms OMA.solution
