import OMAStatements.S_oeis_a002003
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Shortened proof using the same iteration + formal residue Lagrange inversion.

namespace OMAProof.A2003
open PowerSeries

noncomputable def it : ℕ → PowerSeries ℚ
  | 0 => 1
  | k + 1 => 1 + X * it k ^ 2 + X * it k ^ 3

lemma it_st k l : (X : PowerSeries ℚ) ^ (k + 1) ∣ it (k + l) - it k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hs m : (X : PowerSeries ℚ) ^ (m + 1) ∣ it (m + 1) - it m := by
      induction m with
      | zero => exact ⟨2, by simp [it]; ring⟩
      | succ m ihm =>
        obtain ⟨c, hc⟩ := ihm
        exact ⟨c * (it (m + 1) + it m + it (m + 1) ^ 2 + it (m + 1) * it m + it m ^ 2), by
          rw [show it (m + 2) - it (m + 1) = X * ((it (m + 1) - it m) *
            (it (m + 1) + it m + it (m + 1) ^ 2 + it (m + 1) * it m + it m ^ 2)) by simp [it]; ring, hc]; ring⟩
    rw [show it (k + (l + 1)) - it k = (it (k + l + 1) - it (k + l)) + (it (k + l) - it k) by
      rw [show k + (l + 1) = k + l + 1 by omega]; ring]
    exact dvd_add ((pow_dvd_pow X (by omega)).trans (hs _)) ih

noncomputable def Glim : PowerSeries ℚ := mk fun j => coeff j (it j)

lemma Glim_eq : Glim = 1 + X * Glim ^ 2 + X * Glim ^ 3 := by
  have gs k : (X : PowerSeries ℚ) ^ (k + 1) ∣ Glim - it k := X_pow_dvd_iff.2 fun d hd => by
    have := (X_pow_dvd_iff.1 (it_st d (k - d))) d (by omega)
    rw [show d + (k - d) = k by omega, map_sub, sub_eq_zero] at this
    simp [Glim, this]
  rw [← sub_eq_zero]; ext d; rw [map_zero]
  obtain ⟨c1, hc1⟩ := gs (d + 1); obtain ⟨c2, hc2⟩ := gs d
  have hdv : (X : PowerSeries ℚ) ^ (d + 1) ∣ Glim - (1 + X * Glim ^ 2 + X * Glim ^ 3) :=
    ⟨X * c1 - X * c2 * (Glim + it d + Glim ^ 2 + Glim * it d + it d ^ 2), by
      rw [show Glim - (1 + X * Glim ^ 2 + X * Glim ^ 3) = (Glim - it (d + 1)) -
        X * ((Glim - it d) * (Glim + it d + Glim ^ 2 + Glim * it d + it d ^ 2)) by simp [it]; ring, hc1, hc2]; ring⟩
  exact X_pow_dvd_iff.1 hdv d (by omega)

noncomputable def D (d : ℕ) : PowerSeries ℚ := mk fun j => ((d + j).choose d : ℚ)

lemma D_mul d : D d * (1 - X) ^ (d + 1) = 1 := by
  induction d with
  | zero => ext j; rw [pow_one, mul_sub, mul_one, map_sub]; cases j <;> simp [D, coeff_succ_mul_X]
  | succ d ih =>
    rw [pow_succ', ← mul_assoc, show D (d + 1) * (1 - X) = D d by
      ext j; rw [mul_sub, mul_one, map_sub]; cases j with
      | zero => simp [D]
      | succ j =>
        simp only [D, coeff_mk, coeff_succ_mul_X]
        rw [show d + 1 + (j + 1) = d + j + 1 + 1 by omega, Nat.choose_succ_succ,
          show d + 1 + j = d + j + 1 by omega, show d + (j + 1) = d + j + 1 by omega]; push_cast; ring, ih]

lemma dmul (f g : PowerSeries ℚ) : d⁄dX ℚ (f * g) = f * d⁄dX ℚ g + g * d⁄dX ℚ f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma dUi (U Ui : PowerSeries ℚ) (h : U * Ui = 1) : d⁄dX ℚ Ui = -(Ui ^ 2 * d⁄dX ℚ U) := by
  have e := congrArg (d⁄dX ℚ) h; rw [dmul, derivative_one] at e
  linear_combination Ui * e - d⁄dX ℚ Ui * h

lemma res (U Ui : PowerSeries ℚ) (h : U * Ui = 1) (j k : ℕ) :
    coeff (j + k) ((X * U) ^ j * d⁄dX ℚ (X * U) * Ui ^ (j + k + 1)) = if k = 0 then 1 else 0 := by
  have hj : U ^ j * Ui ^ j = 1 := by rw [← mul_pow, h, one_pow]
  rw [show (X * U) ^ j * d⁄dX ℚ (X * U) * Ui ^ (j + k + 1) =
    X ^ j * (Ui ^ k + X * (d⁄dX ℚ U * Ui ^ (k + 1))) by
      rw [dmul, derivative_X]
      linear_combination X ^ j * (U * Ui * Ui ^ k + X * (d⁄dX ℚ U * Ui ^ (k + 1))) * hj +
        X ^ j * Ui ^ k * h,
    coeff_X_pow_mul', if_pos (by omega), show j + k - j = k by omega, map_add]
  cases k with
  | zero => simp
  | succ l =>
    rw [coeff_succ_X_mul, if_neg (by omega)]
    have hc := coeff_derivative (Ui ^ (l + 1)) l
    rw [derivative_pow, dUi U Ui h, Nat.add_sub_cancel,
      show ((l + 1 : ℕ) : PowerSeries ℚ) * Ui ^ l * -(Ui ^ 2 * d⁄dX ℚ U) =
        C (-((l : ℚ) + 1)) * (d⁄dX ℚ U * Ui ^ (l + 2)) by simp; ring, coeff_C_mul] at hc
    have : ((l : ℚ) + 1) * (coeff (l + 1) (Ui ^ (l + 1)) + coeff l (d⁄dX ℚ U * Ui ^ (l + 2))) = 0 := by
      linear_combination -hc
    exact (mul_eq_zero.1 this).resolve_left (by positivity)

lemma key (G : PowerSeries ℚ) (hG : G = 1 + X * G ^ 2 + X * G ^ 3) (m : ℕ) :
    (OMA.S_oeis_a002003.a (m + 1) : ℚ) = -coeff (m + 1) (G⁻¹ ^ (m + 1)) := by
  set Gi := G⁻¹
  have hG0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have hGi : G * Gi = 1 := PowerSeries.mul_inv_cancel G (by rw [hG0]; norm_num)
  set V : PowerSeries ℚ := X * G ^ 2
  set Bq := (1 - V)⁻¹
  have hB : (1 - V) * Bq = 1 := PowerSeries.mul_inv_cancel _ (by simp [V])
  have hGV : G * (1 - V) = 1 + V := by dsimp [V]; linear_combination hG
  have h1G : 1 + G = 2 * Bq := by linear_combination -(1 + G) * hB + Bq * hGV
  have hdGV : (1 - V) * d⁄dX ℚ G = (1 + G) * d⁄dX ℚ V := by
    have e := congrArg (d⁄dX ℚ) hGV; rw [dmul, map_sub, map_add, derivative_one] at e; linear_combination e
  have hdG : d⁄dX ℚ G = 2 * Bq ^ 2 * d⁄dX ℚ V := by
    linear_combination Bq * hdGV - d⁄dX ℚ G * hB + Bq * d⁄dX ℚ V * h1G
  set c : ℚ := -(2 * ((m : ℚ) + 1))
  set P1 : Polynomial ℚ := (1 + Polynomial.X) ^ m
  set Pser : PowerSeries ℚ := C c * ((P1 : PowerSeries ℚ) * D (m + 1))
  set T := trunc (m + 1) Pser
  have hPmul : Pser * (1 - X) ^ (m + 2) = C c * (P1 : PowerSeries ℚ) := by
    rw [show Pser = C c * ((P1 : PowerSeries ℚ) * D (m + 1)) from rfl, mul_assoc, mul_assoc, D_mul (m + 1), mul_one]
  have hLdiv : (Polynomial.X : Polynomial ℚ) ^ (m + 1) ∣
      Polynomial.C c * P1 - (1 - Polynomial.X) ^ (m + 2) * T := Polynomial.X_pow_dvd_iff.2 fun d hd => by
    rw [← Polynomial.coeff_coe]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_one, Polynomial.coe_X]
    rw [← hPmul, show Pser * (1 - X) ^ (m + 2) - (1 - X) ^ (m + 2) * (T : PowerSeries ℚ) =
      (1 - X) ^ (m + 2) * (Pser - (T : PowerSeries ℚ)) by ring]
    exact X_pow_dvd_iff.1 (dvd_mul_of_dvd_right (X_pow_dvd_iff.2 fun e he => by
      simp [T, coeff_trunc, he]) _) d hd
  obtain ⟨S, hS⟩ := hLdiv
  have hA := congrArg (Polynomial.aeval V) hS
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
    P1, map_add] at hA
  change C c * (1 + V) ^ m - (1 - V) ^ (m + 2) * Polynomial.aeval V T =
    V ^ (m + 1) * Polynomial.aeval V S at hA
  have hdec : C c * (1 + V) ^ m * Bq ^ (m + 2) =
      Polynomial.aeval V T + V ^ (m + 1) * Polynomial.aeval V S * Bq ^ (m + 2) := by
    linear_combination Bq ^ (m + 2) * hA + Polynomial.aeval V T * (by rw [← mul_pow, hB, one_pow] : (1 - V) ^ (m + 2) * Bq ^ (m + 2) = 1)
  have hdPhi : d⁄dX ℚ (Gi ^ (m + 1)) =
      (C c * (1 + V) ^ m * Bq ^ (m + 2)) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1) := by
    rw [derivative_pow, dUi G Gi hGi, hdG, Nat.add_sub_cancel,
      show C c = -(2 * ((m : PowerSeries ℚ) + 1)) by
        simp only [c, map_neg, map_mul, map_add, map_natCast, map_one, map_ofNat], hGV.symm, mul_pow]
    push_cast
    linear_combination -(-(2 * ((m : PowerSeries ℚ) + 1))) *
      ((1 - V) ^ m * Bq ^ m * Gi ^ (m + 2) * Bq ^ 2 * d⁄dX ℚ V) *
        (by rw [← mul_pow, hGi, one_pow] : G ^ m * Gi ^ m = 1) -
      (-(2 * ((m : PowerSeries ℚ) + 1))) * (Gi ^ (m + 2) * Bq ^ 2 * d⁄dX ℚ V) *
        (by rw [← mul_pow, hB, one_pow] : (1 - V) ^ m * Bq ^ m = 1)
  have hcoeff : coeff (m + 1) (Gi ^ (m + 1)) * ((m : ℚ) + 1) = coeff m Pser := by
    have hres i (hi : i ∈ Finset.range (m + 1)) :
        coeff m (C (coeff i Pser) * V ^ i * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1)) =
          if i = m then coeff m Pser else 0 := by
      have hi' := Finset.mem_range.1 hi
      have r := res (G ^ 2) (Gi ^ 2) (by rw [← mul_pow, hGi, one_pow]) i (m - i)
      rw [show i + (m - i) = m by omega] at r
      rw [show C (coeff i Pser) * V ^ i * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1) =
        C (coeff i Pser) * ((X * G ^ 2) ^ i * d⁄dX ℚ (X * G ^ 2) * (Gi ^ 2) ^ (m + 1)) by dsimp [V]; ring,
        coeff_C_mul, r]
      by_cases him : i = m
      · subst him; simp
      · rw [if_neg (by omega), if_neg him, mul_zero]
    rw [← coeff_derivative, hdPhi, hdec, add_mul, add_mul, map_add,
      show coeff m (V ^ (m + 1) * Polynomial.aeval V S * Bq ^ (m + 2) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1)) = 0 by
        rw [show V ^ (m + 1) * Polynomial.aeval V S * Bq ^ (m + 2) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1) =
          X ^ (m + 1) * ((G ^ 2) ^ (m + 1) * Polynomial.aeval V S * Bq ^ (m + 2) * d⁄dX ℚ V * (Gi ^ 2) ^ (m + 1)) by
            dsimp [V]; ring, coeff_X_pow_mul', if_neg (by omega)],
      add_zero, show Polynomial.aeval V T = ∑ i ∈ Finset.range (m + 1), C (coeff i Pser) * V ^ i by
        rw [Polynomial.aeval_def, show T = trunc (m + 1) Pser from rfl, eval₂_trunc_eq_sum_range]; rfl,
      Finset.sum_mul, Finset.sum_mul, map_sum, Finset.sum_congr rfl hres,
      Finset.sum_ite_eq' (Finset.range (m + 1)) m, if_pos (Finset.self_mem_range_succ m)]
  have hsum : coeff m Pser = -((m : ℚ) + 1) * (OMA.S_oeis_a002003.a (m + 1) : ℚ) := by
    rw [show Pser = C c * ((P1 : PowerSeries ℚ) * D (m + 1)) from rfl, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, P1, Polynomial.coeff_one_add_X_pow, D, coeff_mk]
    rw [OMA.S_oeis_a002003.a, show m + 1 - 1 = m by omega,
      ← show ∑ i ∈ Finset.range (m + 1), m.choose i * (m + 1 + (m - i)).choose (m + 1) =
        ∑ k ∈ Finset.range (m + 1), m.choose k * (m + 1 + k).choose k by
        rw [← Finset.sum_range_reflect (fun k => m.choose k * (m + 1 + k).choose k)]
        exact Finset.sum_congr rfl fun i hi => by
          have := Finset.mem_range.1 hi
          rw [show m + 1 - 1 - i = m - i by omega, Nat.choose_symm (by omega), Nat.choose_symm_add]]
    rw [show m.succ = m + 1 from rfl]; dsimp [c]; push_cast; ring
  have : coeff (m + 1) (Gi ^ (m + 1)) = -(OMA.S_oeis_a002003.a (m + 1) : ℚ) :=
    mul_right_cancel₀ (by positivity : ((m : ℚ) + 1) ≠ 0) (by rw [hcoeff, hsum]; ring)
  rw [this, neg_neg]

end OMAProof.A2003

theorem OMA.solution : type_of% @OMA.S_oeis_a002003.main :=
  ⟨⟨OMAProof.A2003.Glim, OMAProof.A2003.Glim_eq⟩, fun G F hG hF n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hG0 : PowerSeries.constantCoeff G = 1 := by simpa using congrArg PowerSeries.constantCoeff hG
    have h0 : PowerSeries.constantCoeff G ≠ 0 := by rw [hG0]; norm_num
    rw [show 1 - F = G⁻¹ by
      calc 1 - F = G⁻¹ * G * (1 - F) := by rw [PowerSeries.inv_mul_cancel G h0, one_mul]
        _ = G⁻¹ := by rw [mul_assoc, show G * (1 - F) = 1 by rw [hF]; linear_combination hG, mul_one]]
    exact ⟨OMAProof.A2003.key G hG m, OMAProof.A2003.key G hG m⟩⟩
