import OMAStatements.S_oeis_a268790

-- Reduction oeis-a268790.R1 of A268790
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A268790
-- Source: A268790 team notes on the four symmetric offsets about p

/- Let S be the set of positive offsets d for which both p-d and p+d
are prime. Count three-term progressions a-b, a, a+b in S with b in S.
The only possible repetition among these four offsets is a-b = b.
Such a progression forces seven primes centred at p with step b.
In particular b is divisible by 30 and 3*b < p. Bounding the number
of such b gives a sufficient counting inequality without requiring
distinctness in the count. -/

namespace OMA.R_oeis_a268790_R1
open Finset OMA.S_oeis_a268790

set_option maxHeartbeats 1000000 in
theorem build {p a b : ℕ} (hp : p.Prime) (hb : 0 < b) (lt : b < a)
    (ne : a ≠ 2*b) (hi : a+b < p)
    (ha : (p-a).Prime ∧ (p+a).Prime) (hd : (p-b).Prime ∧ (p+b).Prime)
    (hm : (p-(a-b)).Prime ∧ (p+(a-b)).Prime)
    (hs : (p-(a+b)).Prime ∧ (p+(a+b)).Prime) :
    ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3*p) := by
  let M : Fin 3 → Fin 3 → ℕ :=
    ![![p+a, p-(a+b), p+b],
      ![p-(a-b), p, p+(a-b)],
      ![p-b, p+(a+b), p-a]]
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [M] at h ⊢ <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M] <;>
      first | exact ha.1 | exact ha.2 | exact hd.1 | exact hd.2 | exact hp
            | exact hm.1 | exact hm.2 | exact hs.1 | exact hs.2
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three,M] <;> omega
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_three,M] <;> omega
  · simp [Fin.sum_univ_three,M]
    omega
  · simp [Fin.sum_univ_three,M,Fin.rev]
    omega

/-- Five consecutive terms coprime to 30 force a common step divisible by 30. -/
private theorem step30 (x d : ℕ) (h : ∀ i : Fin 5, (x+i.val*d).Coprime 30) :
    d % 30 = 0 := by
  have tab : ∀ u v : Fin 30,
      (∀ i : Fin 5, Nat.gcd ((u.val+i.val*v.val)%30) 30 = 1) → v.val = 0 := by
    decide +kernel
  apply tab ⟨x%30, Nat.mod_lt _ (by decide)⟩ ⟨d%30, Nat.mod_lt _ (by decide)⟩
  intro i
  change Nat.gcd ((x%30 + i.val*(d%30))%30) 30 = 1
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.mul_mod_mod, Nat.add_mod_mod,
    ← Nat.gcd_rec]
  exact (h i).symm

private theorem degenerate {p b : ℕ} (lo : 100000 < p) (hp : p.Prime)
    (bound : 3*b < p) (h : (p-b).Prime ∧ (p+b).Prime)
    (k : (p-2*b).Prime ∧ (p+2*b).Prime) : b % 30 = 0 := by
  apply step30 (p-2*b)
  intro i
  have small : 30 < p-2*b+i.val*b := by omega
  apply Nat.coprime_of_lt_prime (by decide) small
  have one : (p-2*b)+1*b = p-b := by omega
  have two : (p-2*b)+2*b = p := by omega
  have three : (p-2*b)+3*b = p+b := by omega
  have four : (p-2*b)+4*b = p+2*b := by omega
  fin_cases i
  · change (p-2*b + 0*b).Prime
    simpa using k.1
  · change (p-2*b + 1*b).Prime
    rw [one]
    exact h.1
  · change (p-2*b + 2*b).Prime
    rw [two]
    exact hp
  · change (p-2*b + 3*b).Prime
    rw [three]
    exact h.2
  · change (p-2*b + 4*b).Prime
    rw [four]
    exact k.2

def H1 : Prop := ∀ p : ℕ, p.Prime → 859 < p → p ≤ 100000 →
  ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3*p)

def H2 : Prop := ∀ p : ℕ, p.Prime → 100000 < p →
  let S := (range p).filter fun d => 0 < d ∧ (p-d).Prime ∧ (p+d).Prime
  (S.filter fun b => b % 30 = 0 ∧ 3*b < p).card <
    ((S ×ˢ S).filter fun t => t.1-t.2 ∈ S ∧ t.1+t.2 ∈ S).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268790.main := by
  intro small count p hp lo
  by_cases h : p ≤ 100000
  · exact small p hp lo h
  let S := (range p).filter fun d => 0 < d ∧ (p-d).Prime ∧ (p+d).Prime
  let bad := S.filter fun b => b % 30 = 0 ∧ 3*b < p
  let pairs := (S ×ˢ S).filter fun t => t.1-t.2 ∈ S ∧ t.1+t.2 ∈ S
  have big : bad.card < pairs.card := count p hp (by omega)
  have spec (d : ℕ) (hd : d ∈ S) : d < p ∧ 0 < d ∧ (p-d).Prime ∧ (p+d).Prime :=
    ⟨mem_range.mp (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  by_contra fail
  apply big.not_ge
  apply le_trans _ (card_image_le (s := bad) (f := fun b => (2*b,b)))
  apply card_le_card
  rintro ⟨a,b⟩ hpair
  obtain ⟨hab,hm,hs⟩ := mem_filter.mp hpair
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have u := spec a ha
  have v := spec b hb
  have w := spec (a-b) hm
  have z := spec (a+b) hs
  have eq : a = 2*b := by
    by_contra ne
    exact fail (build hp v.2.1 (by omega : b < a) ne z.1 u.2.2 v.2.2 w.2.2 z.2.2)
  subst a
  have bd : 3*b < p := by omega
  exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,degenerate (by omega) hp bd v.2.2 u.2.2,bd⟩,rfl⟩

end OMA.R_oeis_a268790_R1
