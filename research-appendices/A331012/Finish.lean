import TriangleBijection
import TriangleExactCounts
import Ranking

namespace HeronProof
open TriangleRecords OMA.S_oeis_a331012

theorem counts (p : ℕ × ℕ) (hp : p ∈ HeronRanking.table) : f p.1 = p.2 := by
  have ht : p.1 ≤ limit := by
    have allBounded : ∀ q ∈ recordTable, q.1 ≤ limit := by decide +kernel
    exact allBounded p hp
  exact (f_eq_count ht).trans (record_exact p hp)

theorem from_upper (upper : ∀ A ≤ limit, areas.count A ≤ recordCap A) :
    (a 20=226195200 ∧ f 226195200=42) ∧
    (a 21=230630400 ∧ f 230630400=52) ∧
    (a 22=372556800 ∧ f 372556800=55) :=
  HeronRanking.finish counts fun A h => (f_eq_count h).le.trans (upper A h)
end HeronProof

#print axioms HeronProof.counts
#print axioms HeronProof.from_upper
