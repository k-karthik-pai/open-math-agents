import OMAReductions.R_oeis_a257231_R1_H1_R1_H1_R1

-- Step oeis-a257231.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a257231.R1.H1.R1.H1.R1
-- Credit: @k-karthik-pai
-- H1 := ∀ p : ℕ, 1000003 ≤ p → p ≤ 1001003 → p.Prime →     (∃ k : ℕ, p < k ^ 2 ∧ k ^ 2 < nextPrime p) →     (0 < a p ∧ IsSquare (a p))

theorem OMA.solution : OMA.R_oeis_a257231_R1_H1_R1_H1_R1.H1 := by
  intro p hp1 hp2 _ hk
  rcases hk with ⟨k, hpk, hknp⟩
  have hprime : Nat.Prime 1001017 := by norm_num
  have hle : OMA.S_oeis_a257231.nextPrime p ≤ 1001017 :=
    Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨by omega, hprime⟩
  have hk1001 : 1001 ≤ k := by nlinarith
  nlinarith

