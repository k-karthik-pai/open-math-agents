import OMAStatements.S_oeis_a002050
import Mathlib

-- Shortens the existing proof by @rexmhall09.
-- Credit: @gblacher2 (statement), @rexmhall09 (original proof).
-- Via the triangular system sum_{j<=x} C(x,j) * t(n,j) = (x+1)^n - 1 and Euler's theorem mod p^k,
-- every t(n,j) and hence a(n) = sum_{j<m} t(n,j) mod m has eventual period phi(m) for n >= m.

open OMA.S_oeis_a002050 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a002050.main := by
  let w n j := j.factorial * Nat.stirlingSecond n j
  let t n j := ∑ k ∈ Icc 1 n, n.choose k * w k j
  have hpe x n : x ^ n = ∑ j ∈ range (x + 1), x.choose j * w n j := by
    induction n with
    | zero => rw [pow_zero, sum_range_succ']; simp [w]
    | succ n ih =>
      have hs : ∑ j ∈ range (x + 1), (j + 1) * x.choose (j + 1) * w n j =
          ∑ j ∈ range (x + 1), j * x.choose j * w n (j - 1) := by
        rw [sum_range_succ, sum_range_succ' (f := fun j => j * x.choose j * w n (j - 1))]; simp
      rw [pow_succ', ih, mul_sum,
        sum_congr rfl fun j hj => by
          have : x * x.choose j = j * x.choose j + (j + 1) * x.choose (j + 1) := by
            rw [mul_comm (j + 1), Nat.choose_succ_right_eq, mul_comm (x.choose j), ← add_mul,
              Nat.add_sub_of_le (by simpa using hj)]
          rw [← mul_assoc, this, add_mul],
        sum_add_distrib, hs, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by
        cases j with
        | zero => simp [w]
        | succ j => simp only [w, Nat.stirlingSecond_succ_succ, Nat.add_sub_cancel_right, Nat.factorial_succ j]; ring
  have htr n x : (∑ j ∈ range (x + 1), x.choose j * t n j) + 1 = (x + 1) ^ n := by
    have hb : (∑ k ∈ Icc 1 n, n.choose k * x ^ k) + 1 = (x + 1) ^ n := by
      have h := sum_erase_add (range (n + 1)) (fun k => n.choose k * x ^ k) (mem_range.2 (Nat.succ_pos n))
      rw [show (range (n + 1)).erase 0 = Icc 1 n by ext k; simp; omega] at h
      simpa [add_pow, mul_comm] using h
    rw [← hb]; congr 1
    simp only [t, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun k _ => by
      rw [hpe x k, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hp m x n (hm : 0 < m) (hn : m ≤ n) : x ^ (n + m.totient) ≡ x ^ n [MOD m] := by
    rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hpr hpm
    rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
    by_cases hd : p ∣ x
    · have hk : k ≤ n := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hpr.two_le k)).trans
        ((Nat.le_of_dvd hm hpm).trans hn)
      have hz r (hr : k ≤ r) : x ^ r ≡ 0 [MOD p ^ k] :=
        Nat.modEq_zero_iff_dvd.2 ((pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd hd r))
      exact (hz _ (by omega)).trans (hz _ hk).symm
    · obtain ⟨q, hq⟩ := Nat.totient_dvd_of_dvd hpm
      rw [pow_add, hq, pow_mul]
      simpa using (Nat.ModEq.refl _).mul
        ((Nat.ModEq.pow_totient ((hpr.coprime_iff_not_dvd.2 hd).symm.pow_right k)).pow q)
  have htp m n (hm : 0 < m) (hn : m ≤ n) j : (t (n + m.totient) j : ZMod m) = (t n j : ZMod m) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have h1 := congrArg (Nat.cast : ℕ → ZMod m) (htr (n + m.totient) j)
      have h2 := congrArg (Nat.cast : ℕ → ZMod m) (htr n j)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_mul,
        sum_range_succ, Nat.choose_self, one_mul] at h1 h2
      rw [sum_congr rfl fun i hi => by rw [ih i (mem_range.1 hi)],
        (ZMod.natCast_eq_natCast_iff _ _ _).2 (hp m (j + 1) n hm hn), ← h2] at h1
      exact add_left_cancel (add_right_cancel h1)
  exact fun m hm => ⟨m.totient, m, Nat.totient_pos.2 hm, dvd_rfl, fun n hn => by
    have hc k : (a k : ZMod m) = ∑ j ∈ range m, (t k j : ZMod m) := by
      simp only [a, t, Nat.cast_sum, Nat.cast_mul]; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_; rw [← mul_sum]; congr 1
      simp only [orderedBell, Nat.cast_sum]
      exact (sum_subset (range_mono (le_max_left (i + 1) m)) fun j _ hj => by
          simp [Nat.stirlingSecond_eq_zero_of_lt (by simpa using hj : i < j)]).trans
        (sum_subset (range_mono (le_max_right (i + 1) m)) fun j _ hj => by
          simp [(ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hm (by simpa using hj))]).symm
    rw [← ZMod.natCast_eq_natCast_iff, hc, hc]
    exact sum_congr rfl fun j _ => htp m n hm hn j⟩
