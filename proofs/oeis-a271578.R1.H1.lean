import OMAReductions.R_oeis_a271578_R1

-- Step oeis-a271578.R1.H1 of A271578: every even 2000 < s <= 1000000 is a 4 x 4 prime magic sum.
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A271578
-- Source: reductions/oeis-a271578.R1.lean by @vmancier
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bitmask covering)

/- Every even s in (2000, 1000000] is realized by a single Graeco-Latin family
a = (0, 12, 30, 42) and b = (b0, b1, b2, b3) with b0 + 42 < b1, b1 + 42 < b2,
b2 + 42 < b3, where each b_j, b_j + 12, b_j + 30, b_j + 42 is an odd prime < 10^6.
The odd primes < 10^6 are verified by a binary-doubling Sieve of Eratosthenes
bitmask (167 odd primes < 1000). A branch-skipping binary-tree sumset mask
computes all valid sums b2 + b3, and 19 (resp. 18) pairs (b0, b1) cover the
entire low (2000 < s <= 12000) and high (12000 < s <= 1000000) intervals with
zero exceptions and no external witness table. -/

namespace Magic271578
open OMA.S_oeis_a271578

private def oddPrimesLt1000 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
   719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821,
   823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private theorem oddPrimes_complete :
    ∀ n : Fin 1000, 2 < n.val → n.val % 2 = 1 →
      (∀ d : Fin 32, 2 ≤ d.val → d.val < n.val → n.val % d.val ≠ 0) →
      n.val ∈ oddPrimesLt1000 := by
  decide +kernel

/-- Binary-doubling periodic bitmask: bits `0, d, 2d, ..., (k-1)d` are set. -/
private def stripe (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
    if k = 0 then 0
    else if k = 1 then 1
    else
      let h := k / 2
      let s := stripe d fuel h
      let both := s ||| (s <<< (d * h))
      if k % 2 = 0 then both else both ||| (2 ^ (d * (k - 1)))

private theorem stripe_bit (d : ℕ) (hd : 0 < d) :
    ∀ (fuel k i : ℕ), k < 2 ^ fuel → i < k → (stripe d fuel k).testBit (d * i) = true
  | 0, k, i, hk, hi => by omega
  | fuel + 1, k, i, hk, hi => by
    unfold stripe
    by_cases h0 : k = 0
    · omega
    rw [if_neg h0]
    by_cases h1 : k = 1
    · rw [if_pos h1]
      have : i = 0 := by omega
      subst this
      simp
    rw [if_neg h1]
    dsimp only
    have hlt : k / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      omega
    have hboth : ∀ j, j < 2 * (k / 2) →
        (stripe d fuel (k / 2) ||| (stripe d fuel (k / 2) <<< (d * (k / 2)))).testBit (d * j) = true := by
      intro j hj
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hj1 : j < k / 2
      · exact Or.inl (stripe_bit d hd fuel (k / 2) j hlt hj1)
      · right
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨Nat.mul_le_mul_left d (by omega), ?_⟩
        rw [show d * j - d * (k / 2) = d * (j - k / 2) by rw [Nat.mul_sub_left_distrib]]
        exact stripe_bit d hd fuel (k / 2) (j - k / 2) hlt (by omega)
    by_cases he : k % 2 = 0
    · rw [if_pos he]
      exact hboth i (by omega)
    · rw [if_neg he, Nat.testBit_or, Bool.or_eq_true]
      by_cases hi2 : i < 2 * (k / 2)
      · exact Or.inl (hboth i hi2)
      · right
        have : i = k - 1 := by omega
        subst this
        exact Nat.testBit_two_pow_self

private def clearBits (a b : ℕ) : ℕ := a ^^^ (a &&& b)

private theorem testBit_clearBits (a b i : ℕ) :
    (clearBits a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold clearBits
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

private theorem foldr_clear_sound (xs : List ℕ) (f : ℕ → ℕ) (init i : ℕ)
    (h : (xs.foldr (fun p acc => clearBits acc (f p)) init).testBit i = true) :
    init.testBit i = true ∧ ∀ p ∈ xs, (f p).testBit i = false := by
  induction xs with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    simp only [List.foldr_cons, testBit_clearBits, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := ih h.1
    refine ⟨h1, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.2
    · exact h2 p hp

/-- Bit `k` represents the odd integer `2*k + 1` for `1 ≤ k < 500000`. -/
private def primesMask : ℕ :=
  let allOdd := (2 ^ 499999 - 1) <<< 1
  oddPrimesLt1000.foldr
    (fun p acc => clearBits acc (stripe p 20 (500000 / p + 1) <<< ((3 * p - 1) / 2)))
    allOdd

private theorem primesMask_sound {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 500000)
    (h : primesMask.testBit k = true) : (2 * k + 1).Prime := by
  obtain ⟨-, hclear⟩ := foldr_clear_sound oddPrimesLt1000 _ _ k h
  by_contra hn
  have hp : (2 * k + 1).minFac.Prime := Nat.minFac_prime (by omega)
  set p := (2 * k + 1).minFac with hp_def
  have hdvd : p ∣ 2 * k + 1 := Nat.minFac_dvd (2 * k + 1)
  have hsq : p ^ 2 ≤ 2 * k + 1 := Nat.minFac_sq_le_self (by omega) hn
  have hp_lt : p < 1000 := by
    by_contra hc
    have hpow : 1000000 ≤ p ^ 2 := by simpa using Nat.pow_le_pow_left (by omega : 1000 ≤ p) 2
    omega
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      obtain ⟨m, hm⟩ := hdvd
      have : (p * m) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    · exact h1
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  have hp_mem : p ∈ oddPrimesLt1000 := by
    apply oddPrimes_complete ⟨p, hp_lt⟩ hp_gt2 hp_odd
    intro d hd1 hd2 hmod
    have := Nat.dvd_of_mod_eq_zero hmod
    change d.val ∣ p at this
    change d.val < p at hd2
    rcases hp.eq_one_or_self_of_dvd d.val this with h1 | h2 <;> omega
  obtain ⟨m, hm⟩ := hdvd
  have hm_odd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · exfalso
      have : (p * m) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    · exact h1
  have hm_ge : 3 ≤ m := by
    have : p * p ≤ p * m := by rw [← sq, ← hm]; exact hsq
    have : p ≤ m := Nat.le_of_mul_le_mul_left this (by omega)
    omega
  set i := (m - 3) / 2
  have hk_eq : k = (3 * p - 1) / 2 + p * i := by
    have hm_eq : m = 3 + 2 * i := by omega
    have h2 : 2 * ((3 * p - 1) / 2) = 3 * p - 1 := by omega
    have h1 : 2 * k + 1 = 3 * p + 2 * (p * i) := by
      rw [hm, hm_eq]; ring
    omega
  have hi_lt : i < 500000 / p + 1 := by
    have hpi : i * p ≤ 500000 := by
      have : p * i = i * p := Nat.mul_comm p i
      omega
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (show 0 < p by omega)).mpr hpi)
  have hK_lt : 500000 / p + 1 < 2 ^ 20 := by
    have : 500000 / p ≤ 500000 := Nat.div_le_self _ _
    omega
  have hbit : (stripe p 20 (500000 / p + 1) <<< ((3 * p - 1) / 2)).testBit k = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show k - (3 * p - 1) / 2 = p * i by omega]
    exact stripe_bit p (by omega) 20 (500000 / p + 1) i hK_lt hi_lt
  have hfalse := hclear p hp_mem
  rw [hfalse] at hbit
  cases hbit

/-- Bit `k` set iff `2k+1, 2k+13, 2k+31, 2k+43` are all odd primes `< 10^6`. -/
private def pa : ℕ :=
  primesMask &&& (primesMask >>> 6) &&& (primesMask >>> 15) &&& (primesMask >>> 21) &&&
    (2 ^ 499979 - 1)

private theorem pa_primes {k : ℕ} (hk1 : 1 ≤ k) (h : pa.testBit k = true) :
    (2 * k + 1).Prime ∧ (2 * k + 13).Prime ∧ (2 * k + 31).Prime ∧ (2 * k + 43).Prime := by
  unfold pa at h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h6⟩, h15⟩, h21⟩, hlt⟩ := h
  refine ⟨primesMask_sound hk1 (by omega) h0,
    ?_, ?_, ?_⟩
  · have := primesMask_sound (show 1 ≤ k + 6 by omega) (by omega) (by rwa [Nat.add_comm] at h6)
    rwa [show 2 * (k + 6) + 1 = 2 * k + 13 by omega] at this
  · have := primesMask_sound (show 1 ≤ k + 15 by omega) (by omega) (by rwa [Nat.add_comm] at h15)
    rwa [show 2 * (k + 15) + 1 = 2 * k + 31 by omega] at this
  · have := primesMask_sound (show 1 ≤ k + 21 by omega) (by omega) (by rwa [Nat.add_comm] at h21)
    rwa [show 2 * (k + 21) + 1 = 2 * k + 43 by omega] at this

/-- Branch-skipping binary-tree sumset: ORs `((m >>> (k + step)) <<< (2*k + step))` over all
set bits `k` of `s` (offset by `off`), representing sums `k2 + k3` with `k2 + step ≤ k3`. -/
private def sumPairs (m step : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, off, s => if s &&& 1 = 1 then (m >>> (off + step)) <<< (2 * off + step) else 0
  | f + 1, off, s =>
    if s = 0 then 0
    else
      let h := 2 ^ f
      sumPairs m step f off (s &&& (2 ^ h - 1)) ||| sumPairs m step f (off + h) (s >>> h)

private theorem sumPairs_sound (m step : ℕ) :
    ∀ (f off s i : ℕ), (sumPairs m step f off s).testBit i = true →
      ∃ k2 k3 : ℕ, off ≤ k2 ∧ s.testBit (k2 - off) = true ∧
        k2 + step ≤ k3 ∧ m.testBit k3 = true ∧ k2 + k3 = i
  | 0, off, s, i, hi => by
    unfold sumPairs at hi
    split_ifs at hi with hs
    · rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true,
        decide_eq_true_eq] at hi
      refine ⟨off, i - off, le_rfl, ?_, by omega, ?_, by omega⟩
      · simp only [Nat.sub_self, Nat.testBit_zero]
        have : s % 2 = 1 := by
          have : s &&& 1 = s % 2 := by
            rw [show (1 : ℕ) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
          omega
        simp [this]
      · have hm2 := hi.2
        rwa [show off + step + (i - (2 * off + step)) = i - off by omega] at hm2
    · simp at hi
  | f + 1, off, s, i, hi => by
    unfold sumPairs at hi
    split_ifs at hi with hz
    · simp at hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hlo | hhi
    · obtain ⟨k2, k3, hle, hsb, hstep, hm, hsum⟩ := sumPairs_sound m step f off _ i hlo
      rw [Nat.testBit_and, Bool.and_eq_true] at hsb
      exact ⟨k2, k3, hle, hsb.1, hstep, hm, hsum⟩
    · obtain ⟨k2, k3, hle, hsb, hstep, hm, hsum⟩ := sumPairs_sound m step f (off + 2 ^ f) _ i hhi
      have heq : 2 ^ f + (k2 - (off + 2 ^ f)) = k2 - off := by
        generalize 2 ^ f = h at hle ⊢; omega
      have hle' : off ≤ k2 := by
        generalize 2 ^ f = h at hle; omega
      rw [Nat.testBit_shiftRight, heq] at hsb
      exact ⟨k2, k3, hle', hsb, hstep, hm, hsum⟩

private def sliceRange (m lo hi : ℕ) : ℕ :=
  ((m >>> lo) &&& (2 ^ (hi - lo) - 1)) <<< lo

private theorem sliceRange_sound {m lo hi k : ℕ} (h : (sliceRange m lo hi).testBit k = true) :
    lo ≤ k ∧ m.testBit k = true := by
  unfold sliceRange at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h
  refine ⟨h.1, ?_⟩
  have h21 := h.2.1
  rwa [show lo + (k - lo) = k by omega] at h21

private def qLo : ℕ := sumPairs pa 22 12 0 (sliceRange pa 200 3000)
private def qHi : ℕ := sumPairs pa 22 18 0 (sliceRange pa 1250 250000)

private def pairsLo : List (ℕ × ℕ) :=
  [(5, 29), (33, 68), (99, 168), (14, 75), (15, 99), (8, 68), (8, 119), (90, 168),
   (5, 33), (8, 33), (5, 90), (8, 35), (14, 48), (15, 75), (33, 168), (113, 168),
   (5, 48), (5, 113), (29, 125)]

private def pairsHi : List (ℕ × ℕ) :=
  [(5, 29), (8, 183), (33, 300), (48, 183), (5, 873), (125, 740), (15, 48),
   (168, 398), (113, 575), (15, 510), (300, 740), (68, 194), (29, 315),
   (113, 1034), (68, 398), (15, 363), (785, 1190), (5, 48)]

private def checkPair (loK : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (1 ≤ p.1) && decide (p.1 + 22 ≤ p.2) && decide (p.2 + 22 ≤ loK) &&
    pa.testBit p.1 && pa.testBit p.2

private theorem pairsLo_ok : pairsLo.all (checkPair 200) = true := by decide +kernel
private theorem pairsHi_ok : pairsHi.all (checkPair 1250) = true := by decide +kernel

private def coverOf (q : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  ps.foldr (fun p acc => (q <<< (p.1 + p.2)) ||| acc) 0

private def wantLo : ℕ := (2 ^ 5000 - 1) <<< 957
private def wantHi : ℕ := (2 ^ 494000 - 1) <<< 5957

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
private theorem certLo : wantLo &&& coverOf qLo pairsLo = wantLo := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private theorem certHi : wantHi &&& coverOf qHi pairsHi = wantHi := by decide +kernel

private theorem coverOf_sound (q : ℕ) (ps : List (ℕ × ℕ)) (i : ℕ)
    (h : (coverOf q ps).testBit i = true) :
    ∃ p ∈ ps, p.1 + p.2 ≤ i ∧ q.testBit (i - (p.1 + p.2)) = true := by
  induction ps with
  | nil => simp [coverOf] at h
  | cons p ps ih =>
    simp only [coverOf, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨p, List.mem_cons_self, h1.1, h1.2⟩
    · obtain ⟨p', hp', hle, hq⟩ := ih h2
      exact ⟨p', List.mem_cons_of_mem _ hp', hle, hq⟩

private theorem exists_quad (t : ℕ) (hlo : 957 ≤ t) (hhi : t ≤ 499956) :
    ∃ k0 k1 k2 k3 : ℕ,
      1 ≤ k0 ∧ k0 + 22 ≤ k1 ∧ k1 + 22 ≤ k2 ∧ k2 + 22 ≤ k3 ∧
      pa.testBit k0 = true ∧ pa.testBit k1 = true ∧ pa.testBit k2 = true ∧ pa.testBit k3 = true ∧
      k0 + k1 + k2 + k3 = t := by
  have extract : ∀ (loK hiK fuel : ℕ) (ps : List (ℕ × ℕ)),
      ps.all (checkPair loK) = true →
      (coverOf (sumPairs pa 22 fuel 0 (sliceRange pa loK hiK)) ps).testBit t = true →
      ∃ k0 k1 k2 k3 : ℕ,
        1 ≤ k0 ∧ k0 + 22 ≤ k1 ∧ k1 + 22 ≤ k2 ∧ k2 + 22 ≤ k3 ∧
        pa.testBit k0 = true ∧ pa.testBit k1 = true ∧ pa.testBit k2 = true ∧ pa.testBit k3 = true ∧
        k0 + k1 + k2 + k3 = t := by
    intro loK hiK fuel ps hps hcov
    obtain ⟨p, hp, hple, hq⟩ := coverOf_sound _ ps t hcov
    have hchk := List.all_eq_true.mp hps p hp
    simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨h1, h01⟩, h1l⟩, hp0⟩, hp1⟩ := hchk
    obtain ⟨k2, k3, -, hs2, h23, hp3, hsum⟩ := sumPairs_sound pa 22 fuel 0 _ _ hq
    rw [Nat.sub_zero] at hs2
    obtain ⟨h2lo, hp2⟩ := sliceRange_sound hs2
    exact ⟨p.1, p.2, k2, k3, h1, h01, by omega, h23, hp0, hp1, hp2, hp3, by omega⟩
  by_cases hmid : t < 5957
  · have hw : wantLo.testBit t = true := by
      unfold wantLo
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      omega
    have hit := congrArg (fun x => x.testBit t) certLo
    rw [Nat.testBit_and, hw, Bool.true_and] at hit
    exact extract 200 3000 12 pairsLo pairsLo_ok hit
  · have hw : wantHi.testBit t = true := by
      unfold wantHi
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      omega
    have hit := congrArg (fun x => x.testBit t) certHi
    rw [Nat.testBit_and, hw, Bool.true_and] at hit
    exact extract 1250 250000 18 pairsHi pairsHi_ok hit

private def av : Fin 4 → ℕ
  | 0 => 0
  | 1 => 12
  | 2 => 30
  | 3 => 42

private def L1 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 0 | 1, 3 => 1
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 0
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 3 | 3, 3 => 2

private def L2 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 0
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 3 | 2, 3 => 2
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 0 | 3, 3 => 1

private theorem L_inj : ∀ i j k l : Fin 4,
    L1 i j = L1 k l → L2 i j = L2 k l → i = k ∧ j = l := by
  decide

private theorem isMagic_of_quad {k0 k1 k2 k3 : ℕ}
    (h0 : 1 ≤ k0) (h01 : k0 + 22 ≤ k1) (h12 : k1 + 22 ≤ k2) (h23 : k2 + 22 ≤ k3)
    (p0 : pa.testBit k0 = true) (p1 : pa.testBit k1 = true)
    (p2 : pa.testBit k2 = true) (p3 : pa.testBit k3 = true) :
    IsMagicSum (2 * (k0 + k1 + k2 + k3 + 44)) := by
  let bv : Fin 4 → ℕ := ![2 * k0 + 1, 2 * k1 + 1, 2 * k2 + 1, 2 * k3 + 1]
  let M : Fin 4 → Fin 4 → ℕ := fun i j => av (L1 i j) + bv (L2 i j)
  have hprime_b : ∀ j : Fin 4, ∀ i : Fin 4, (av i + bv j).Prime := by
    have hq0 := pa_primes h0 p0
    have hq1 := pa_primes (by omega) p1
    have hq2 := pa_primes (by omega) p2
    have hq3 := pa_primes (by omega) p3
    intro j i
    fin_cases j <;> fin_cases i <;>
      dsimp [av, bv] <;>
      first
      | exact (by simpa using hq0.1) | exact (by convert hq0.2.1 using 1; omega)
      | exact (by convert hq0.2.2.1 using 1; omega) | exact (by convert hq0.2.2.2 using 1; omega)
      | exact (by simpa using hq1.1) | exact (by convert hq1.2.1 using 1; omega)
      | exact (by convert hq1.2.2.1 using 1; omega) | exact (by convert hq1.2.2.2 using 1; omega)
      | exact (by simpa using hq2.1) | exact (by convert hq2.2.1 using 1; omega)
      | exact (by convert hq2.2.2.1 using 1; omega) | exact (by convert hq2.2.2.2 using 1; omega)
      | exact (by simpa using hq3.1) | exact (by convert hq3.2.1 using 1; omega)
      | exact (by convert hq3.2.2.1 using 1; omega) | exact (by convert hq3.2.2.2 using 1; omega)
  refine ⟨M, fun i j => hprime_b (L2 i j) (L1 i j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k l heq
    have hav : ∀ x : Fin 4, av x ≤ 42 := by intro x; fin_cases x <;> decide
    have hj : L2 i j = L2 k l := by
      have h1 := hav (L1 i j); have h2 := hav (L1 k l)
      dsimp only [M] at heq
      generalize L2 i j = j1 at heq ⊢
      generalize L2 k l = j2 at heq ⊢
      fin_cases j1 <;> fin_cases j2 <;> dsimp [bv] at heq <;> omega
    have hi : L1 i j = L1 k l := by
      dsimp only [M] at heq
      rw [hj] at heq
      have h3 : av (L1 i j) = av (L1 k l) := by omega
      generalize L1 i j = i1 at h3 ⊢
      generalize L1 k l = i2 at h3 ⊢
      fin_cases i1 <;> fin_cases i2 <;> dsimp [av] at h3 <;> omega
    exact L_inj i j k l hi hj
  · intro i; fin_cases i <;> simp [Fin.sum_univ_four, M, L1, L2, av, bv] <;> ring
  · intro j; fin_cases j <;> simp [Fin.sum_univ_four, M, L1, L2, av, bv] <;> ring
  · simp [Fin.sum_univ_four, M, L1, L2, av, bv]; ring
  · simp [Fin.sum_univ_four, M, L1, L2, av, bv, Fin.rev]; ring

end Magic271578

theorem OMA.solution : OMA.R_oeis_a271578_R1.H1 := by
  intro n he hlo hhi
  obtain ⟨m, hm⟩ := he
  obtain ⟨k0, k1, k2, k3, h0, h01, h12, h23, p0, p1, p2, p3, hsum⟩ :=
    Magic271578.exists_quad (m - 44) (by omega) (by omega)
  have hn : n = 2 * (k0 + k1 + k2 + k3 + 44) := by omega
  rw [hn]
  exact Magic271578.isMagic_of_quad h0 h01 h12 h23 p0 p1 p2 p3
