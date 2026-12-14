import OMAReductions.R_oeis_a191363_R1_H1_R2_H2_R1

-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a191363_R1_H1_R2_H2_R1_H2_R1
open ArithmeticFunction

/- Eliminate the deficiency and the even multiplier k = 2t.
The cofactor now lies on a progression with a prescribed divisor sum. -/
def H1 : Prop :=
  ∀ p e t : ℕ, p.Prime → Odd p → 3 ≤ e → Odd e → 0 < t →
    let G := ∑ i ∈ Finset.range (e+1), p^i
    let m := p+t*G
    3 ∣ m → p%3=1 → e%3 ≠ 2 →
    Odd m → p.Coprime m → m.Coprime G → m.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ m = q^f) →
    sigma 1 m ≠ 2*(p-1+t*p^e)

def H2 : Prop :=
  ∀ p e t : ℕ, p.Prime → Odd p → 3 ≤ e → Odd e → 0 < t →
    let G := ∑ i ∈ Finset.range (e+1), p^i
    let m := p+t*G
    ¬3 ∣ m →
    Odd m → p.Coprime m → m.Coprime G → m.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ m = q^f) →
    sigma 1 m ≠ 2*(p-1+t*p^e)

private lemma residue (p n : ℕ) (hp : p%3=1) :
    (∑ i ∈ Finset.range n, p^i)%3 = n%3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero, show (∑ i ∈ Finset.range n, p^(i+1)) = p*(∑ i ∈ Finset.range n, p^i) by simp [Finset.mul_sum, pow_succ'], Nat.add_mod,
      Nat.mul_mod, hp, ih]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 m p e k hm ho hp hpo cop powerful he heo hk even _ _ c np
  let S := ∑ i ∈ Finset.range e, p^i
  let G := ∑ i ∈ Finset.range (e+1), p^i
  let d := 2*m-sigma 1 m
  change d = 2+k*S → 2*m ≠ d*p+k
  intro hd eq
  have ds : d+sigma 1 m = 2*m := by dsimp [d] at hd ⊢; omega
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero even
  have pos : 0 < t := by omega
  have gs : G = p*S+1 := by
    dsimp [G,S]
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    simp [pow_succ']
  have rep : m = p+t*G := by
    rw [gs]
    rw [ht] at hd eq
    nlinarith only [eq, congrArg (fun x : ℕ => x*p) hd]
  have sm : sigma 1 m = 2*(p-1+t*p^e) := by
    have ga : G = S+p^e := Finset.sum_range_succ _ _
    rw [ht] at hd
    have := hp.pos
    rw [ga] at rep
    nlinarith only [ds, hd, rep, show p-1+1=p by omega]
  have ct : m.Coprime t := by
    have gm := Nat.gcd_dvd_left m t
    have gt := Nat.gcd_dvd_right m t
    have gp : m.gcd t ∣ p := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left gt G)).mpr
      (by rw [← rep]; exact gm)
    exact Nat.eq_one_of_dvd_one (by simpa [cop.gcd_eq_one] using Nat.dvd_gcd gp gm)
  by_cases dm : 3 ∣ m
  · have nd : ¬3 ∣ G := fun dg => by
      have := Nat.dvd_gcd dm dg
      rw [show m.gcd G = 1 from c] at this
      omega
    have rp : p%3=1 := by
      have low : ¬3 ∣ p := fun dp => by
        have := Nat.dvd_gcd dp dm
        rw [show p.gcd m = 1 from cop] at this
        omega
      by_contra bad
      have r : p%3=2 := by omega
      have z : ∀ j : ℕ, (∑ i ∈ Finset.range (2*j), p^i)%3=0 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            pow_succ p (2*j), Nat.add_mod, Nat.add_mod _ (p^(2*j)), ih, Nat.mul_mod _ p, r]
          omega
      apply nd
      obtain ⟨u, hu⟩ := heo
      exact Nat.dvd_of_mod_eq_zero (by unfold G; rw [show e+1=2*(u+1) by omega]; exact z _)
    have re : e%3 ≠ 2 := by
      have a : G%3 = (e+1)%3 := residue p _ rp
      omega
    subst m
    exact h1 p e t hp hpo he heo pos dm rp re ho cop c ct powerful np sm
  · subst m
    exact h2 p e t hp hpo he heo pos dm ho cop c ct powerful np sm

end OMA.R_oeis_a191363_R1_H1_R2_H2_R1_H2_R1
