import OMAReductions.R_oeis_a006881_R1_H1_R1_H1_R1

-- Step oeis-a006881.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a006881.R1.H1.R1.H1.R1
-- Credit: @k-karthik-pai
-- H2 := ∀ n : ℕ, Odd n → 100000 < n → n ≤ 100000000 → n % 4 = 0 →     (¬ ∃ p r s : ℕ, p.Prime ∧ r.Prime ∧ s.Prime ∧ p ≠ r ∧ p ≠ s ∧ n = p * (r + s)) →     IsSumOfTwo n

theorem OMA.solution : OMA.R_oeis_a006881_R1_H1_R1_H1_R1.H2 := by
  rintro n ⟨k, rfl⟩ _ _ h4 _
  omega

