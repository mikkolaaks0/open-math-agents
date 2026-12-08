import OMAReductions.R_OeisA262403_conjecture_4_R1

/-!
For the 780 admissible intervals, recover the pair of endpoints from the
integer part of the fractional part multiplied by 2^32. Exactly one pair
of intervals needs the same return value. The prefix sums are verified
against the actual prime-counting function on the triangular numbers.
The finite range and its unique coincidence were identified in reduction
83398 by @eltociear, based on Zhi-Wei Sun's OEIS A262403 conjecture.
-/
namespace OMA.A262403Intervals

-- Small-count verification follows the Apache-2.0 A038771 H1 verifier by @LostBee.
def CT : List ℕ := [0,0,0,1,2,2,3,3,4,4,4,4,5,5,6,6,6,6,7,7,8,8,8,8,9,9,9,9,9,9,10,10,11,11,11,11,11,11,12,12,12,12,13,13,14,14,14,14,15,15,15,15,15,15,16,16,16,16,16,16,17,17,18,18,18,18,18,18,19,19,19,19,20,20,21,21,21,21,21,21,22,22,22,22,23,23,23,23,23,23,24,24,24,24,24,24,24,24,25,25,25,25,26,26,27,27,27,27,28,28,29,29,29,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,31,31,31,31,32,32,32,32,32,32,33,33,34,34,34,34,34,34,34,34,34,34,35,35,36,36,36,36,36,36,37,37,37,37,37,37,38,38,38,38,39,39,39,39,39,39,40,40,40,40,40,40,41,41,42,42,42,42,42,42,42,42,42,42,43,43,44,44,44,44,45,45,46,46,46,46,46,46,46,46,46,46,46,46,47,47,47,47,47,47,47,47,47,47,47,47,48,48,48,48,49,49,50,50,50,50,51,51,51,51,51,51,52,52,53,53,53,53,53,53,53,53,53,53,54,54,54,54,54,54,55,55,55,55,55,55,56,56,56,56,56,56,57,57,58,58,58,58,58,58,59,59,59,59,60,60,61,61,61,61,61,61,61,61,61,61,62,62,62,62,62,62,62,62,62,62,62,62,62,62,63,63,63,63,64,64,65,65,65,65,66,66,66,66,66,66,66,66,66,66,66,66,66,66,67,67,67,67,67,67,68,68,68,68,68,68,68,68,68,68,69,69,70,70,70,70,71,71,71,71,71,71,72,72,72,72,72,72,72,72,73,73,73,73,73,73,74,74,74,74,74,74,75,75,75,75,76,76,76,76,76,76,77,77,77,77,77,77,77,77,78,78,78,78,79,79,79,79,79,79,79,79,80,80,80,80,80,80,80,80,80,80,81,81,82,82,82,82,82,82,82,82,82,82,83,83,84,84,84,84,84,84,85,85,85,85,86,86,86,86,86,86,87,87,87,87,87,87,87,87,88,88,88,88,89,89,90,90,90,90,91,91,91,91,91,91,91,91,91,91,91,91,92,92,92,92,92,92,92,92,93,93,93,93,94,94,94,94,94,94,94,94,95,95,95,95,96,96,96,96,96,96,97,97,97,97,97,97,97,97,97,97,97,97,98,98,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,100,100,100,100,100,100,101,101,101,101,101,101,101,101,101,101,102,102,102,102,102,102,103,103,103,103,103,103,104,104,105,105,105,105,105,105,106,106,106,106,106,106,106,106,106,106,107,107,107,107,107,107,108,108,108,108,108,108,109,109,110,110,110,110,110,110,111,111,111,111,111,111,112,112,112,112,113,113,114,114,114,114,114,114,114,114,114,114,114,114,115,115,115,115,115,115,115,115,115,115,116,116,117,117,117,117,118,118,118,118,118,118,119,119,119,119,119,119,120,120,121,121,121,121,121,121,121,121,121,121,121,121,122,122,122,122,123,123,123,123,123,123,124,124,124,124,124,124,124,124,125,125,125,125,125,125,125,125,125,125,126,126,126,126,126,126,126,126,127,127,127,127,127,127,127,127,127,127,128,128,128,128,128,128,128,128,129,129,129,129,129,129,130,130,130,130,130,130,131,131,131,131,132,132,132,132,132,132,132,132,133,133,133,133,133,133,134,134,134,134,135,135,135,135,135,135,135,135,136,136,136,136,137,137,137,137,137,137,137,137,137,137,137,137,137,137,138,138,138,138,138,138,138,138,138,138,139,139,139,139,139,139,139,139,139,139,139,139,140,140,141,141,141,141,141,141,141,141,141,141]

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

-- Counting primes below 821 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 822 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 821) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]


def lookupCount (i : ℕ) : ℕ := CT.getD (Nat.triangular i + 1) 0

theorem exact_count (i : Fin 41) : OeisA262403.primeCountTriangular i.val = lookupCount i.val := by
  have bound : ∀ j : Fin 41, Nat.triangular j.val + 1 ≤ 821 := by decide +kernel
  exact count_CT (Nat.triangular i.val + 1) (bound i)

def pref (n : ℕ) : ℚ := ([0,0,0,1/2,5/6,13/12,5/4,11/8,107/72,1249/792,9139/5544,18971/11088,6529/3696,2235/1232,6859/3696,62963/33264,320359/166320,651113/332640,660353/332640,8695469/4324320,8798429/4324320,204526027/99459360,1032576071/497296800,115753919/55255200,3384491251/1602400800,105720429181/49674424800,106473071981/49674424800,107182706621/49674424800,3990597357377/1837953717600,317095144950383/145198343690400,106274565553661/48399447896800,961311034772629/435595031071200,45399416149849163/20472966460346400,15202071263620921/6824322153448800,86524199502376819/38671158869543200,2345821176281559913/1044121289477666400,44744622564262582747/19838304500075661600,493994330434168015817/218221349500832277600,495726245906396843417/218221349500832277600,65158359563238818765227/28586996784609028365600,8955282256948327199201699/3916418559491436886087200,8983058275100748737400899/3916418559491436886087200] : List ℚ)[n]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem table_step : ∀ i : Fin 41, pref (i.val+1) =
    pref i.val + (lookupCount i.val : ℚ)⁻¹ := by decide +kernel

theorem step (i : Fin 41) : pref (i.val+1) =
    pref i.val + (OeisA262403.primeCountTriangular i.val : ℚ)⁻¹ := by
  rw [exact_count i]
  exact table_step i

theorem prefix_sum (n : ℕ) (hn : n ≤ 41) :
    ∑ i ∈ Finset.range n, (OeisA262403.primeCountTriangular i : ℚ)⁻¹ = pref n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    exact (step ⟨n, by omega⟩).symm

theorem interval_sum (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ 40) :
    ∑ i ∈ Finset.Icc j k, (OeisA262403.primeCountTriangular i : ℚ)⁻¹ =
      pref (k+1) - pref j := by
  have heq : Finset.Icc j k = Finset.Ico j (k+1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [heq, Finset.sum_Ico_eq_sub _ (by omega : j ≤ k+1),
    prefix_sum _ (by omega), prefix_sum _ (by omega)]

/-- Each of the 251 buckets carries an eleven-bit offset into a 2048-slot table.
The kernel verifies the returned endpoint codes on every admissible interval. -/
def bucketOffsets : ℕ := 0x100280901400005007034000010010020140200000600001000006014038040080000300200c0080000b00200c0080000402c03003000000008060000040380100a0080a809000000000010000040100000a000000040000000080e000038020040040000000800403401002002018008010040000080100000400002000010008030080100100600800801800020018010050000040080300e0000080400600001805000000040020000040080000600801801002000000020000000680100000803002004024000000000100080400000800001000014000000000040100000200000000010004010000000000180200001003000000000010010040000280300400400001002014008000000000080b00a01800001002030008000000080280100e0040080600a014000030000000000201200c03000002004028000020100100200402c02001004024000000000000080200200800801

def endpointCodes : ℕ := 0x5133d400000000000003aa32c00000000000000002cf89ce140000054c00000000000000000000000000000000000108c29000001ba06a1264dc875961ae0006b00015a8c457000001701cf000000000000006025b80028c00023c33000000428998000000000000000000000000000000000000000005194723c1eb0a800324000000000000000049f000eb8000001244d83490d8a4000002fc000001e88000000000000073a0000051a3140000000000000106d9a564618000005b60000000032a0000032700000000000510000000000000000000040a0000000000000000226000804000000000000000000000108155000002622807fcf50000000006240027c4bc00238800b7ead528800516000000000000016f000000000005e98dc780db8003827a80018570600000204c7c2082c8000004987ea3400000000000000000cc800001278000004fe0000000000109c00200000000c400000000000000000000609d53583a865a141e80013dd197a000000000000000000000000000000000080c50dc35b45154791c0f0ac4006130008bde4000000eb0000000000022827e0000006f8b6942000003d35a400000000552000000008eca95802ce65400000000000000002b45bb472f4598000001a8800000001ad80000000000570000bf4000000006980000039ef1c0000000000000000000000b4000000aa000000000002768002b6b440000000000000000000c96a1800000000000000000024e80000040c961df1b217debaa4110b34db0b00000000000000000000000000000003c6a300031e0005c2ae000000000002f64a032e000000000000000000000130d6800054e00000000000c1400000000000000001d23000000000146c002120011d40000000000000000000000002f80000000000000000000000b82001fc00051a000002330000000000000000000000000000001510005480000000000000000460000000000007500000000000000000356df5a8000a851e2520000000000025b00099400000000000000000000000017e000000000000010868f800001320000000000000000000000000000000000000000003785a80000000000000000000001f94a06e5949e200000182000a8a4583909b27e001ea86511c4c80010974c00000000000000003260008e2254740000016f8004488940000056c00000000000002f5000000000000c31d93b0000000000011580000000000000000000001dd3680000030700199a3b8000000000000000000000000000000000000000003f8000fc15400541000158000000000000000000000000000000000000000000000000000039c5f00000000000000000cba63800000001a98000005949496fa88000000851fe0004205b0b896a51100250c8400000000000000003220000030300061000000000000000008f60028e8009e288c002370000000015a000bec0000041800000000000001a74ca0000017b800000000ff80050ec18000000000000000000000000000000000000000000000027a000000000000000000000000000000000001520000004740000000000000000000000000002fa000001fa800000ffc00000000000000000000000024f3c26e00000000000196800000000004c6000bd8aa00000000000000000001bd1de0006d4003842f65e80030a0000000000000000000000000be400000000000000000003ac000c283c000004f0851324000004baf3cb22360000000000000000198000000000740bf000000002b00000016c800000000000a245ca8d660980de475151132785183c800c280023cba30008e400000000001d6800000000004478a2000000009e6000de9d23cc00000352352960e99aa0000000000000000000000000002cc90811a4c4321d9000002669b045ad3c000000000000032c00000000000000002a30000000000000018e000780dc1ba8a4599596482d1fa00000000000000001270000006400000000000000197a3d1c62e800000000000004ef000000000000000028b8006f28b00000000000000000000000000000000018463d000000000000006608105e256638439670000019180083a000000009e4d5c0000000000000000000002b6000000000d41bc3a27940020900000109b1f0000000034a0dc000001a50004ed999ceb8460c4b9125080000000051c00000000744000000000000000000000058a23000000001910001643186d8ef000000001fe0000012e000000000001e8000000df800000000000af1b1a40004f60009e4000009960012c8000000000000000000000000000000003f700000000000000000000ac1aa00000000000000000001e45f400000192000000000000000000047600000000000d5800000000001be000ad6231eb1070c64c239bcc000000001bb0007e0001e400000000000000001f900000108156ad65c0adc0018d00000000000bd600000000000934ee1b3000984000000006bcec24e0003b8000006b2820389e737c315bb800134456b713e74a000005404a800151000000a0d6580000000000000837125988000000000000017a00073000000000000b92cc3880022236476c690d31e22a8640000002a4000000000000000000000000000000000b18952724424c9d735c1b000302946bd67a1eb6aa001d0000000000000008895a8c100038400072d1e178000000000000000000000000000000000768d8b4d00000000000692000708004987f45c000000000003584c0000000000000000056d00000000278796000660f50000000000000000000190000000000001c8000003f6176ab16a80000055cb5800000000001586980000000000000000000000fcc0000000082c0000000057a62800000000002630000000037b000d2000000000001430000000000000000062c000000000000035c000001bc41f000002b8800000000000000000000000046a001a580000000000000000000000000008a10341c0000000000000000000000000000000000012603809927a450002810000012f800000351508ab594e90000007f6000e0000890444368003d22589d4708f400000000742000000000005a8002572ac0000000088a000000004a600000000000000003ce70098800000000000a9800000000002d8194cac0000055e3cd8f00000000000000000dce12000000000000000000000000000151ca80004ac00000000000000000000000000016d00000000000000f24000000013b80000020a1844f0622841d48c92f1169488312e114ea5550005a6000001d034e0004880031f1340000026a999ad10c6121a0002ff00000000000adefe80039c00000000000000954c6000b2a000000000000010500093600000000000000000da00000000000162000b4800000dfc00285000000002075e80028b000000000000000000000000000000237bfd2c200000000000a0a118002ba00000000000000000000005b0000000000000000000000000000000000000000000000000000000000000cce1d1c14c21124104e92d0c05048c19499800000180302000003a80005800000010c000001018981749500084c0000000000061cfd8000000000020f000000000000007f0ae0007f36508d9e379a20c7f5be4788c89385a374a29f8a0255c5c13b277c245103b8a05ae759e51ad000eac000002be0013227d000df97f000000ff227800000000000005a8aac000000000000000000089c00000000dd862000000380004221db65c00000000001b90000002dc00000000fc1c08000000000000083400000472000000000000e6000000002fe000c9b32280ca00009c84a45c0000000000000000000000be000000e9c00000896001073d26ea6924d1381287e887c000d6b70338762162408d134566a81aa39f10250c2c0801f827c2b854

def decode (h : ℕ) : ℕ :=
  let offset := (bucketOffsets >>> (11 * (h % 251))) % 2048
  let slot := ((h % 2048) + offset) % 2048
  (endpointCodes >>> (11 * slot)) % 2048

def tag (q : ℚ) : ℕ := (⌊q * 4294967296⌋ : ℤ).toNat

def code (j k : ℕ) : ℕ := if j = 4 ∧ k = 4 then 87 else j*41+k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row2 : ∀ k : Fin 41, 2 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 2))) = code 2 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row3 : ∀ k : Fin 41, 3 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 3))) = code 3 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row4 : ∀ k : Fin 41, 4 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 4))) = code 4 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row5 : ∀ k : Fin 41, 5 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 5))) = code 5 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row6 : ∀ k : Fin 41, 6 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 6))) = code 6 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row7 : ∀ k : Fin 41, 7 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 7))) = code 7 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row8 : ∀ k : Fin 41, 8 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 8))) = code 8 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row9 : ∀ k : Fin 41, 9 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 9))) = code 9 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row10 : ∀ k : Fin 41, 10 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 10))) = code 10 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row11 : ∀ k : Fin 41, 11 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 11))) = code 11 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row12 : ∀ k : Fin 41, 12 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 12))) = code 12 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row13 : ∀ k : Fin 41, 13 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 13))) = code 13 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row14 : ∀ k : Fin 41, 14 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 14))) = code 14 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row15 : ∀ k : Fin 41, 15 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 15))) = code 15 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row16 : ∀ k : Fin 41, 16 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 16))) = code 16 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row17 : ∀ k : Fin 41, 17 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 17))) = code 17 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row18 : ∀ k : Fin 41, 18 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 18))) = code 18 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row19 : ∀ k : Fin 41, 19 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 19))) = code 19 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row20 : ∀ k : Fin 41, 20 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 20))) = code 20 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row21 : ∀ k : Fin 41, 21 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 21))) = code 21 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row22 : ∀ k : Fin 41, 22 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 22))) = code 22 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row23 : ∀ k : Fin 41, 23 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 23))) = code 23 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row24 : ∀ k : Fin 41, 24 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 24))) = code 24 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row25 : ∀ k : Fin 41, 25 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 25))) = code 25 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row26 : ∀ k : Fin 41, 26 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 26))) = code 26 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row27 : ∀ k : Fin 41, 27 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 27))) = code 27 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row28 : ∀ k : Fin 41, 28 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 28))) = code 28 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row29 : ∀ k : Fin 41, 29 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 29))) = code 29 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row30 : ∀ k : Fin 41, 30 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 30))) = code 30 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row31 : ∀ k : Fin 41, 31 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 31))) = code 31 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row32 : ∀ k : Fin 41, 32 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 32))) = code 32 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row33 : ∀ k : Fin 41, 33 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 33))) = code 33 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row34 : ∀ k : Fin 41, 34 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 34))) = code 34 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row35 : ∀ k : Fin 41, 35 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 35))) = code 35 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row36 : ∀ k : Fin 41, 36 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 36))) = code 36 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row37 : ∀ k : Fin 41, 37 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 37))) = code 37 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row38 : ∀ k : Fin 41, 38 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 38))) = code 38 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row39 : ∀ k : Fin 41, 39 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 39))) = code 39 k.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem row40 : ∀ k : Fin 41, 40 ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref 40))) = code 40 k.val := by decide +kernel

theorem recover : ∀ j k : Fin 41, 1 < j.val → j.val ≤ k.val →
    decode (tag (Int.fract (pref (k.val+1)-pref j.val))) = code j.val k.val := by
  intro ⟨j,hj⟩ k hlo hle
  change 1 < j at hlo
  change j ≤ k.val at hle
  by_cases h21 : j < 21
  ·
    by_cases h11 : j < 11
    ·
      by_cases h6 : j < 6
      ·
        by_cases h4 : j < 4
        ·
          by_cases h3 : j < 3
          ·
            have eq : j = 2 := by omega
            subst j
            exact row2 k hle
          ·
            have eq : j = 3 := by omega
            subst j
            exact row3 k hle
        ·
          by_cases h5 : j < 5
          ·
            have eq : j = 4 := by omega
            subst j
            exact row4 k hle
          ·
            have eq : j = 5 := by omega
            subst j
            exact row5 k hle
      ·
        by_cases h8 : j < 8
        ·
          by_cases h7 : j < 7
          ·
            have eq : j = 6 := by omega
            subst j
            exact row6 k hle
          ·
            have eq : j = 7 := by omega
            subst j
            exact row7 k hle
        ·
          by_cases h9 : j < 9
          ·
            have eq : j = 8 := by omega
            subst j
            exact row8 k hle
          ·
            by_cases h10 : j < 10
            ·
              have eq : j = 9 := by omega
              subst j
              exact row9 k hle
            ·
              have eq : j = 10 := by omega
              subst j
              exact row10 k hle
    ·
      by_cases h16 : j < 16
      ·
        by_cases h13 : j < 13
        ·
          by_cases h12 : j < 12
          ·
            have eq : j = 11 := by omega
            subst j
            exact row11 k hle
          ·
            have eq : j = 12 := by omega
            subst j
            exact row12 k hle
        ·
          by_cases h14 : j < 14
          ·
            have eq : j = 13 := by omega
            subst j
            exact row13 k hle
          ·
            by_cases h15 : j < 15
            ·
              have eq : j = 14 := by omega
              subst j
              exact row14 k hle
            ·
              have eq : j = 15 := by omega
              subst j
              exact row15 k hle
      ·
        by_cases h18 : j < 18
        ·
          by_cases h17 : j < 17
          ·
            have eq : j = 16 := by omega
            subst j
            exact row16 k hle
          ·
            have eq : j = 17 := by omega
            subst j
            exact row17 k hle
        ·
          by_cases h19 : j < 19
          ·
            have eq : j = 18 := by omega
            subst j
            exact row18 k hle
          ·
            by_cases h20 : j < 20
            ·
              have eq : j = 19 := by omega
              subst j
              exact row19 k hle
            ·
              have eq : j = 20 := by omega
              subst j
              exact row20 k hle
  ·
    by_cases h31 : j < 31
    ·
      by_cases h26 : j < 26
      ·
        by_cases h23 : j < 23
        ·
          by_cases h22 : j < 22
          ·
            have eq : j = 21 := by omega
            subst j
            exact row21 k hle
          ·
            have eq : j = 22 := by omega
            subst j
            exact row22 k hle
        ·
          by_cases h24 : j < 24
          ·
            have eq : j = 23 := by omega
            subst j
            exact row23 k hle
          ·
            by_cases h25 : j < 25
            ·
              have eq : j = 24 := by omega
              subst j
              exact row24 k hle
            ·
              have eq : j = 25 := by omega
              subst j
              exact row25 k hle
      ·
        by_cases h28 : j < 28
        ·
          by_cases h27 : j < 27
          ·
            have eq : j = 26 := by omega
            subst j
            exact row26 k hle
          ·
            have eq : j = 27 := by omega
            subst j
            exact row27 k hle
        ·
          by_cases h29 : j < 29
          ·
            have eq : j = 28 := by omega
            subst j
            exact row28 k hle
          ·
            by_cases h30 : j < 30
            ·
              have eq : j = 29 := by omega
              subst j
              exact row29 k hle
            ·
              have eq : j = 30 := by omega
              subst j
              exact row30 k hle
    ·
      by_cases h36 : j < 36
      ·
        by_cases h33 : j < 33
        ·
          by_cases h32 : j < 32
          ·
            have eq : j = 31 := by omega
            subst j
            exact row31 k hle
          ·
            have eq : j = 32 := by omega
            subst j
            exact row32 k hle
        ·
          by_cases h34 : j < 34
          ·
            have eq : j = 33 := by omega
            subst j
            exact row33 k hle
          ·
            by_cases h35 : j < 35
            ·
              have eq : j = 34 := by omega
              subst j
              exact row34 k hle
            ·
              have eq : j = 35 := by omega
              subst j
              exact row35 k hle
      ·
        by_cases h38 : j < 38
        ·
          by_cases h37 : j < 37
          ·
            have eq : j = 36 := by omega
            subst j
            exact row36 k hle
          ·
            have eq : j = 37 := by omega
            subst j
            exact row37 k hle
        ·
          by_cases h39 : j < 39
          ·
            have eq : j = 38 := by omega
            subst j
            exact row38 k hle
          ·
            by_cases h40 : j < 40
            ·
              have eq : j = 39 := by omega
              subst j
              exact row39 k hle
            ·
              have eq : j = 40 := by omega
              subst j
              exact row40 k hle

end OMA.A262403Intervals

open OMA.A262403Intervals in
theorem OMA.solution : OMA.R_OeisA262403_conjecture_4_R1.H1 := by
  intro j k s t hj hjk hjs hst hne heq hj40 hk40 hs40 ht40
  rw [interval_sum j k hjk hk40, interval_sum s t hst ht40] at heq
  have h₁ := recover ⟨j,by omega⟩ ⟨k,by omega⟩ hj hjk
  have h₂ := recover ⟨s,by omega⟩ ⟨t,by omega⟩ (show 1 < s by omega) hst
  have same : code j k = code s t := h₁.symm.trans ((congrArg (fun q => decode (tag q)) heq).trans h₂)
  by_cases h₃ : j = 4 ∧ k = 4
  · obtain ⟨rfl,rfl⟩ := h₃
    by_cases h₄ : s = 4 ∧ t = 4
    · obtain ⟨rfl,rfl⟩ := h₄
      exact (hne rfl).elim
    · have hs : 87 = s*41+t := by simpa [code,h₄] using same
      omega
  · by_cases h₄ : s = 4 ∧ t = 4
    · obtain ⟨rfl,rfl⟩ := h₄
      have hs : j*41+k = 87 := by simpa [code,h₃] using same
      have hj2 : j = 2 := by omega
      exact ⟨hj2,by omega,rfl,rfl⟩
    · have hs : j*41+k = s*41+t := by simpa [code,h₃,h₄] using same
      have hjs' : j = s := by omega
      have hkt : k = t := by omega
      exact (hne (Prod.ext hjs' hkt)).elim
