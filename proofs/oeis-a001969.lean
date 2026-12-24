import OMAStatements.S_oeis_a001969

-- Problem: A001969 (Ratushnyak's conjecture): n has an even number of ones in binary iff n is
--   rotr(x) XOR rotl(x) for some x, both one-place rotations taken within the binary width of x.
-- Original proof: @alan-phobos-claude. Shortened by @MistyDay86 and @k-karthik-pai.

open OMA.S_oeis_a001969 Finset

namespace A001969

lemma oe {n w : ℕ} (h : n < 2 ^ w) : ones n = ∑ i ∈ range w, (n.testBit i).toNat := by
  have sb {a b : ℕ} (ha : n < 2 ^ a) (hb : n < 2 ^ b) :
      ∑ i ∈ range a, (n.testBit i).toNat = ∑ i ∈ range b, (n.testBit i).toNat := by
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha (by omega)).symm
    exact sum_subset (range_subset_range.2 hle) fun i _ hi => by
      rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by simpa using hi)))]; rfl
  exact sb Nat.lt_log2_self h

def ix (w s : ℕ) := if 2 * s + 1 < w then 2 * s + 1 else 2 * s + 1 - w
def τ (w p : ℕ) := if p % 2 = 0 then p / 2 else (p + w) / 2
def ch (N : ℕ → Bool) (w : ℕ) (c : Bool) : ℕ → Bool
  | 0 => c
  | s + 1 => ch N w c s ^^ N (ix w s)

lemma chp (N : ℕ → Bool) (w : ℕ) (c : Bool) (t : ℕ) :
    (ch N w c t).toNat % 2 = (c.toNat + ∑ s ∈ range t, (N (ix w s)).toNat) % 2 := by
  induction t with
  | zero => simp [ch]
  | succ t ih => rw [ch, sum_range_succ]; cases h1 : ch N w c t <;> cases h2 : N (ix w t) <;> simp_all <;> omega

lemma surj (n : ℕ) (hev : Even (ones n)) : ∃ x, rotatedXor x = n := by
  let r := width n; let w := 2 * r + 1
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hw : n < 2 ^ w := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (show r ≤ w by dsimp [w]; omega))
  have h1w : 1 % w = 1 := Nat.mod_eq_of_lt (by omega)
  have hs : ∑ s ∈ range w, (n.testBit (ix w s)).toNat = ones n := by
    rw [oe hw]
    exact sum_nbij (ix w)
      (fun _ _ => by simp only [mem_range, ix] at *; split_ifs <;> omega)
      (fun _ _ _ _ h => by simp only [coe_range, Set.mem_Iio, ix] at *; split_ifs at h <;> omega)
      (fun j hj => by
        rw [mem_coe, mem_range] at hj
        exact ⟨if j % 2 = 1 then j / 2 else (j + w) / 2,
          by rw [mem_coe, mem_range]; split_ifs <;> omega,
          by simp only [ix]; split_ifs <;> omega⟩)
      (fun _ _ => rfl)
  have hc0 c : ch n.testBit w c w = c := by
    have := chp n.testBit w c w; rw [hs] at this; have := Nat.even_iff.1 hev
    cases c <;> cases h : ch n.testBit w _ w <;> simp_all
    omega
  have chx t : ch n.testBit w true t = !ch n.testBit w false t := by
    induction t with | zero => rfl | succ t ih => simp [ch, ih]
  obtain ⟨c, hc⟩ : ∃ c, ch n.testBit w c r = true := by
    cases h : ch n.testBit w false r
    · exact ⟨true, by rw [chx, h]; rfl⟩
    · exact ⟨false, h⟩
  let B := BitVec.ofBoolListLE (List.ofFn fun p : Fin w => ch n.testBit w c (τ w p))
  let x := B.toNat
  have hb j (hj : j < w) : x.testBit j = ch n.testBit w c (τ w j) := by
    simp only [x, B, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj, Option.getD_some]
  have hv j (hj : j < w) : (BitVec.ofNat w x).getLsbD j = ch n.testBit w c (τ w j) := by
    rw [BitVec.getLsbD_ofNat, hb j hj]; simp [hj]
  have hwd : width x = w := by
    have ht : x.testBit (w - 1) = true := by
      rw [hb _ (by omega), τ, if_pos (by omega), show (w - 1) / 2 = r by omega, hc]
    have hg := Nat.ge_two_pow_of_testBit ht
    unfold width
    rw [(Nat.log2_eq_iff (by have := Nat.one_le_two_pow (n := w - 1); omega)).2
      ⟨hg, by rw [Nat.sub_add_cancel (by omega)]; simpa [x, B] using B.isLt⟩]; omega
  refine ⟨x, ?_⟩
  unfold rotatedXor; rw [hwd]; apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_xor]
  by_cases hi : i < w
  · rw [show ((BitVec.ofNat w x).rotateRight 1).getLsbD i =
        ch n.testBit w c (τ w (if i < w - 1 then 1 + i else i - (w - 1))) by
      rw [BitVec.getLsbD_rotateRight, h1w]; split_ifs <;> (simp [*]; exact hv _ (by omega))]
    rw [show ((BitVec.ofNat w x).rotateLeft 1).getLsbD i =
        ch n.testBit w c (τ w (if i < 1 then w - 1 + i else i - 1)) by
      rw [BitVec.getLsbD_rotateLeft, h1w]; split_ifs <;> (simp [*]; exact hv _ (by omega))]
    have ws : ix w (τ w (if i < 1 then w - 1 + i else i - 1)) = i ∧
        (τ w (if i < w - 1 then 1 + i else i - (w - 1)) = τ w (if i < 1 then w - 1 + i else i - 1) + 1 ∨
         (τ w (if i < w - 1 then 1 + i else i - (w - 1)) = 0 ∧ τ w (if i < 1 then w - 1 + i else i - 1) + 1 = w)) := by
      simp only [τ, ix]; split_ifs <;> omega
    set t := τ w (if i < 1 then w - 1 + i else i - 1)
    obtain ⟨hi', h1 | ⟨h0, h1⟩⟩ := ws
    · rw [h1, ch, hi']; cases ch n.testBit w c t <;> cases n.testBit i <;> rfl
    · rw [h0, show ch n.testBit w c 0 = ch n.testBit w c (t + 1) by rw [h1, hc0]; rfl, ch, hi']
      cases ch n.testBit w c t <;> cases n.testBit i <;> rfl
  · rw [Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, h1w, hi,
      show ¬ i < w - 1 by omega, show ¬ i < 1 by omega]

lemma er (m : ℕ) (v : BitVec (m + 1)) :
    Even (∑ i ∈ range (m + 1), ((v.rotateRight 1 ^^^ v.rotateLeft 1).getLsbD i).toNat) := by
  rcases m with _ | m
  · simp [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
  have h1 : 1 % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  have hr : ∑ i ∈ range (m + 1 + 1), ((v.rotateRight 1).getLsbD i).toNat = ∑ i ∈ range (m + 1 + 1), (v.getLsbD i).toNat := by
    rw [sum_range_succ, sum_range_succ' (fun i => (v.getLsbD i).toNat)]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by
      simp [BitVec.getLsbD_rotateRight, h1, mem_range.1 hi, Nat.add_comm 1 i]) (by simp [h1])
  have hl : ∑ i ∈ range (m + 1 + 1), ((v.rotateLeft 1).getLsbD i).toNat = ∑ i ∈ range (m + 1 + 1), (v.getLsbD i).toNat := by
    rw [sum_range_succ' (fun i => ((v.rotateLeft 1).getLsbD i).toNat), sum_range_succ (fun i => (v.getLsbD i).toNat)]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by
      rw [mem_range] at hi; simp [h1, hi, BitVec.getLsbD_eq_getElem (show i < m + 1 + 1 by omega)]) (by simp [h1])
  have hs := sum_congr rfl fun i (_ : i ∈ range (m + 1 + 1)) =>
    (show ((v.rotateRight 1).getLsbD i ^^ (v.rotateLeft 1).getLsbD i).toNat +
      ((v.rotateRight 1).getLsbD i && (v.rotateLeft 1).getLsbD i).toNat +
      ((v.rotateRight 1).getLsbD i && (v.rotateLeft 1).getLsbD i).toNat =
      ((v.rotateRight 1).getLsbD i).toNat + ((v.rotateLeft 1).getLsbD i).toNat by
      cases (v.rotateRight 1).getLsbD i <;> cases (v.rotateLeft 1).getLsbD i <;> rfl)
  simp only [sum_add_distrib, hr, hl] at hs
  simp only [BitVec.getLsbD_xor]; exact Nat.even_iff.2 (by omega)

end A001969

theorem OMA.solution : type_of% @OMA.S_oeis_a001969.main :=
  fun n => ⟨A001969.surj n, fun ⟨x, hx⟩ => hx ▸ by
    rw [rotatedXor, A001969.oe (BitVec.isLt _)]
    exact A001969.er _ _⟩
