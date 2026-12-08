import TriangleAreas

namespace TriangleRecords

def recordTable : List (ℕ × ℕ) :=
  [(3,1), (63,2), (1575,3), (5760,4), (24255,5), (51975,6), (80640,7),
   (172800,8), (322560,9), (403200,11), (1209600,13), (2822400,15),
   (4435200,17), (8870400,19), (15523200,20), (17740800,26), (53222400,30),
   (125798400,34), (146764800,35), (226195200,42), (230630400,52),
   (372556800,55)]

def recordCap (A : ℕ) : ℕ :=
  ((recordTable.filter fun p => p.1 ≤ A).map Prod.snd).foldl max 0

end TriangleRecords
