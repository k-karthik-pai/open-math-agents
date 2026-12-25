import OMAStatements.S_mo_402858

-- Source: https://mathoverflow.net/questions/402858
-- Credit: @k-karthik-pai
open OMA.S_mo_402858

theorem OMA.solution : type_of% @OMA.S_mo_402858.main := by
  have elem (A : Set ZFSet.{0}) : (∃ B, ElemOf A B) ↔ IsSetClass A := by
    constructor
    · rintro ⟨_, x, hx, _⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨Set.univ, x, hx, Set.mem_univ _⟩
  have proper : ¬ IsSetClass russell := by
    rintro ⟨x, hx⟩
    have h : x ∈ toClass x := hx.symm ▸ (show x ∈ russell from ZFSet.mem_irrefl x)
    exact ZFSet.mem_irrefl x h
  have empty (A : Set ZFSet.{0}) : ¬ IsSetClass A ↔ singletonClass A = ∅ := by
    constructor
    · intro h
      exact Set.eq_empty_of_forall_notMem (fun x hx => h ⟨x, hx⟩)
    · rintro e ⟨x, hx⟩
      have h : x ∈ singletonClass A := hx
      rw [e] at h
      exact h
  have univ : russell = Set.univ := Set.eq_univ_of_forall ZFSet.mem_irrefl
  refine ⟨elem, proper, fun B h => proper ((elem _).mp ⟨B, h⟩), ⟨russell, rfl⟩,
    (empty _).mp proper, empty, ?_, univ, univ ▸ proper⟩
  intro x
  apply Set.ext
  intro y
  change toClass y = toClass x ↔ y ∈ ({x} : Set ZFSet.{0})
  rw [Set.mem_singleton_iff]
  refine ⟨fun e => ZFSet.ext fun z => ?_, congrArg toClass⟩
  change z ∈ toClass y ↔ z ∈ toClass x
  rw [e]
