import OMAReductions.R_oeis_a217157_R1_H1_R1_H2_R1

-- Reduction oeis-a217157.R1.H1.R1.H2.R1.H1.R1 of step oeis-a217157.R1.H1.R1.H2.R1.H1
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

-- Write n = 5m and lift m through two decimal places.
-- Each eliminated progression has an explicit exponent and digit pair.
def H1 : Prop := ∀ m : ℕ, m % 40960000 ∈ ([12494029, 32974029, 1025229, 17409229, 21505229, 37889229, 23143629] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)

def H2 : Prop := ∀ m : ℕ, m % 40960000 ∈ ([1114829, 5210829, 13402829, 17498829, 21594829, 25690829, 33882829, 37978829, 9716429, 3162829, 11354829, 35930829, 19956429] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)

def H3 : Prop := ∀ m : ℕ, m % 40960000 ∈ ([90829, 12378829, 16474829, 20570829, 32858829, 36954829, 4596429, 12788429, 25076429, 33268429, 1729229, 5825229, 22209229, 26305229, 2138829, 6234829, 10330829, 22618829, 26714829, 30810829, 2548429, 14836429, 23028429, 35316429, 11969229, 36545229] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)

-- Adapted from the certification lemmas in reduction oeis-a217157.R1.H1.R2.H2.R1.H1.R1.
theorem digit_reduce (x i d : ℕ) (hi : i < d) :
    x / 10^i % 10 = (x % 10^d) / 10^i % 10 := by
  have power : 10^d = 10^i * 10^(d-i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [power, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem certify (a v k i t : ℕ)
    (hk : 1 ≤ k ∧ k ≤ 15)
    (hd : 10^(i+2) ∣ 5^k*v)
    (hs : 10^(i+1) ≤ (5*a)^k)
    (he : (5*a)^k / 10^i % 10 = (5*a)^k / 10^(i+1) % 10) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 15 ∧ HasRepeatedDigit ((5*(a+v*t))^j) := by
  have hm : a+v*t ≡ a [MOD v] := by simp [Nat.ModEq]
  have hc := ((hm.pow k).mul_left' (5^k)).of_dvd hd
  rw [← mul_pow, ← mul_pow] at hc
  have hl : i+1 < (Nat.digits 10 ((5*(a+v*t))^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 (Nat.le_add_right a _)) k)
  refine ⟨k,hk.1,hk.2,i,hl,?_⟩
  rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ hl,
    digit_reduce _ i (i+2) (by omega), digit_reduce _ (i+1) (i+2) (by omega), (show (5*(a+v*t))^k % 10^(i+2) = (5*a)^k % 10^(i+2) from hc),
    ← digit_reduce _ i (i+2) (by omega), ← digit_reduce _ (i+1) (i+2) (by omega)]
  exact he

private theorem lift_ten (P : ℕ → Prop) (a v t : ℕ)
    (cover : ∀ j : Fin 10, ∀ q : ℕ, P ((a+v*j.val)+(10*v)*q)) : P (a+v*t) := by
  have h := cover ⟨t%10, Nat.mod_lt _ (by decide)⟩ (t/10)
  change P (a + v * (t % 10) + 10 * v * (t / 10)) at h
  rw [show a + v * (t % 10) + 10 * v * (t / 10) = a + v * (t % 10 + 10 * (t / 10)) by ring,
    Nat.mod_add_div] at h
  exact h

private theorem case1 (h : H1) (t : ℕ) :
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(206029+409600*t))^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 206029 409600 t
  intro j t
  fin_cases j
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 206029 4096000 t
    intro j t
    fin_cases j
    · exact certify 206029 40960000 4 6 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 4302029 40960000 7 9 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 8398029 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact h (12494029+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 16590029 40960000 8 10 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 20686029 40960000 4 6 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 24782029 40960000 7 9 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 28878029 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact h (32974029+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 37070029 40960000 8 10 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 615629 4096000 13 13 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1025229 4096000 t
    intro j t
    fin_cases j
    · exact h (1025229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 5121229 40960000 8 10 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 9217229 40960000 9 11 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 13313229 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact h (17409229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (21505229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 25601229 40960000 8 10 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 29697229 40960000 9 11 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 33793229 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact h (37889229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · exact certify 1434829 4096000 9 10 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 1844429 4096000 12 13 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 2254029 4096000 13 13 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2663629 4096000 t
    intro j t
    fin_cases j
    · exact certify 2663629 40960000 13 14 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 6759629 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 10855629 40960000 12 14 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 14951629 40960000 9 11 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 19047629 40960000 4 6 t (by decide) (by decide) (by decide) (by decide)
    · exact h (23143629+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 27239629 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 31335629 40960000 12 14 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 35431629 40960000 9 11 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 39527629 40960000 4 6 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 3073229 4096000 13 13 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 3482829 4096000 9 10 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 3892429 4096000 12 13 t (by decide) (by decide) (by decide) (by decide)

private theorem case2 (h : H2) (t : ℕ) :
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(295629+409600*t))^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 295629 409600 t
  intro j t
  fin_cases j
  · exact certify 295629 4096000 7 8 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 705229 4096000 11 12 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1114829 4096000 t
    intro j t
    fin_cases j
    · exact h (1114829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (5210829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 9306829 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact h (13402829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (17498829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (21594829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (25690829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 29786829 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact h (33882829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (37978829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1524429 4096000 t
    intro j t
    fin_cases j
    · exact certify 1524429 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 5620429 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact h (9716429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 13812429 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 17908429 40960000 12 14 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 22004429 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 26100429 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 30196429 40960000 15 14 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 34292429 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 38388429 40960000 12 14 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 1934029 4096000 12 13 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 2343629 4096000 7 8 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 2753229 4096000 11 12 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 3162829 4096000 t
    intro j t
    fin_cases j
    · exact h (3162829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 7258829 40960000 11 13 t (by decide) (by decide) (by decide) (by decide)
    · exact h (11354829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 15450829 40960000 15 14 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 19546829 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 23642829 40960000 15 14 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 27738829 40960000 11 13 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 31834829 40960000 15 14 t (by decide) (by decide) (by decide) (by decide)
    · exact h (35930829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 40026829 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 3572429 4096000 t
    intro j t
    fin_cases j
    · exact certify 3572429 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 7668429 40960000 11 13 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 11764429 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 15860429 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact h (19956429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 24052429 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 28148429 40960000 11 13 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 32244429 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 36340429 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 40436429 40960000 13 14 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 3982029 4096000 12 13 t (by decide) (by decide) (by decide) (by decide)

private theorem case3 (h : H3) (t : ℕ) :
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*(90829+409600*t))^k) := by
  apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 90829 409600 t
  intro j t
  fin_cases j
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 90829 4096000 t
    intro j t
    fin_cases j
    · exact h (90829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 4186829 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 8282829 40960000 11 13 t (by decide) (by decide) (by decide) (by decide)
    · exact h (12378829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (16474829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (20570829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 24666829 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 28762829 40960000 11 13 t (by decide) (by decide) (by decide) (by decide)
    · exact h (32858829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (36954829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 500429 4096000 t
    intro j t
    fin_cases j
    · exact certify 500429 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact h (4596429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 8692429 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact h (12788429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 16884429 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 20980429 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact h (25076429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 29172429 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact h (33268429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 37364429 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 910029 4096000 12 13 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 1319629 4096000 7 8 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 1729229 4096000 t
    intro j t
    fin_cases j
    · exact h (1729229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (5825229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 9921229 40960000 7 9 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 14017229 40960000 9 11 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 18113229 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact h (22209229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (26305229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 30401229 40960000 7 9 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 34497229 40960000 9 11 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 38593229 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2138829 4096000 t
    intro j t
    fin_cases j
    · exact h (2138829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (6234829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (10330829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 14426829 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 18522829 40960000 12 14 t (by decide) (by decide) (by decide) (by decide)
    · exact h (22618829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (26714829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact h (30810829+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 34906829 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 39002829 40960000 12 14 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 2548429 4096000 t
    intro j t
    fin_cases j
    · exact h (2548429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 6644429 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 10740429 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact h (14836429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 18932429 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
    · exact h (23028429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 27124429 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 31220429 40960000 3 5 t (by decide) (by decide) (by decide) (by decide)
    · exact h (35316429+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 39412429 40960000 2 4 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 2958029 4096000 12 13 t (by decide) (by decide) (by decide) (by decide)
  · exact certify 3367629 4096000 7 8 t (by decide) (by decide) (by decide) (by decide)
  · apply lift_ten (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5*m)^k)) 3777229 4096000 t
    intro j t
    fin_cases j
    · exact certify 3777229 40960000 9 11 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 7873229 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact h (11969229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 16065229 40960000 13 14 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 20161229 40960000 7 9 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 24257229 40960000 9 11 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 28353229 40960000 1 3 t (by decide) (by decide) (by decide) (by decide)
    · exact certify 32449229 40960000 13 14 t (by decide) (by decide) (by decide) (by decide)
    · exact h (36545229+40960000*t) (by rw [Nat.add_mul_mod_self_left]; decide)
    · exact certify 40641229 40960000 7 9 t (by decide) (by decide) (by decide) (by decide)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n _ hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with a | a | a
  · have e : n = 5*(206029+409600*(n/2048000)) := by omega
    rw [e]
    exact case1 h1 (n/2048000)
  · have e : n = 5*(295629+409600*(n/2048000)) := by omega
    rw [e]
    exact case2 h2 (n/2048000)
  · have e : n = 5*(90829+409600*(n/2048000)) := by omega
    rw [e]
    exact case3 h3 (n/2048000)

end OMA.R_oeis_a217157_R1_H1_R1_H2_R1_H1_R1
