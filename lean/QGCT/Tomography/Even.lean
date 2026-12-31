module

public import QGCT.Tomography.Assemble

/-!
# The even truncated moment problem for two involutions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} {L d : ℕ} {m : Data I}

theorem transitions {v : Index I (L+1) → E} (h : gram ℂ v = base m (L+1))
    (hc : Cancels m (2*(L+1))) (b : Bool) :
    Paired (v ∘ extend) (v ∘ push b) := by
  have he (i j : Index I (L+1)) :
      ⟪v i,v j⟫_ℂ = m i.1 j.1 (i.2.val.reverse ++ j.2.val) :=
    congrArg (fun M => M i j) h
  constructor
  · intro i j
    simp only [Function.comp_apply,he,push,extend,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    apply Eq.symm
    exact hc _ _ _ _ _ (by
      rw [List.length_reverse]
      have := i.2.property
      have := j.2.property
      omega)
  intro i j
  simp only [Function.comp_apply,he,push,extend,List.reverse_cons,List.append_assoc,
    List.singleton_append]

theorem lift_base {v : Index I L → E} [FiniteDimensional ℂ E]
    (h : gram ℂ v = base m L) (hc : Cancels m (2*L)) :
    ∃ A : Experiment E, Follows A v := by
  cases L with
  | zero =>
    refine ⟨⟨fun _ => LinearIsometry.id,fun _ _ => rfl⟩,?_⟩
    intro i w b hw
    omega
  | succ L =>
    let a := fun _ : Bool => v ∘ extend
    let t := fun b => v ∘ push b
    have ht : ∀ b, Paired (a b) (t b) := transitions h hc
    refine ⟨realize a t,?_⟩
    intro i w b hw
    exact realize_eq ht b (i,⟨w,Nat.le_of_lt_succ hw⟩)

theorem even [Fintype I] :
    Possible m (2*L) d ↔
      Cancels m (2*L) ∧ (base m L).PosSemidef ∧ (base m L).rank ≤ d := by
  constructor
  · rintro ⟨A,x,h⟩
    exact ⟨h.cancels,positive_rank.mp ⟨_,h.base_eq le_rfl⟩⟩
  rintro ⟨hc,h⟩
  obtain ⟨v,hv⟩ := positive_rank.mpr h
  obtain ⟨A,ha⟩ := lift_base hv hc
  exact ⟨A,seeds v,read_base (by rwa [trajectory ha] : gram ℂ (state A (seeds v) L) = base m L)⟩

end QGCT.Tomography
