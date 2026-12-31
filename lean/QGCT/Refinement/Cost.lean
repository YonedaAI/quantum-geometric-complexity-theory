module

public import QGCT.Transport.Codes

/-!
# Cost of imposing coordinate zeros and freeing a disjoint subspace
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open QGCT.Transport
variable {I J B C : Type*} [Fintype I]

def silent (A : Finset I) : Submodule ℂ (I → ℂ) where
  carrier := {x | ∀ i ∈ A, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} h k i hi => by rw [Pi.add_apply,h i hi,k i hi,add_zero]
  smul_mem' := fun c _ h i hi => by rw [Pi.smul_apply,h i hi,smul_zero]

theorem silent_dim (A : Finset I) :
    Fintype.card I ≤ finrank ℂ (silent A) + #A := by
  let r : (I → ℂ) →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun x i => x i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : LinearMap.ker r ≤ silent A := by
    intro x hx i hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
  have hd := LinearMap.finrank_range_add_finrank_ker r
  have hr := Submodule.finrank_le (LinearMap.range r)
  rw [finrank_pi, Fintype.card_coe] at hr
  rw [finrank_pi] at hd
  have ht := Submodule.finrank_mono hk
  omega

theorem impose (W : Submodule ℂ (I → ℂ)) (A : Finset I) :
    finrank ℂ W ≤ finrank ℂ (W ⊓ silent A : Submodule ℂ (I → ℂ)) + #A := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (silent A)
  have hs := Submodule.finrank_le (W ⊔ silent A : Submodule ℂ (I → ℂ))
  rw [finrank_pi] at hs
  have ha := silent_dim A
  omega

theorem release [DecidableEq I] (W : Submodule ℂ (I → ℂ)) (A E : Finset I) (ha : A ⊆ E)
    (he : Disjoint (W ⊓ silent A) (silent Eᶜ)) :
    finrank ℂ W + #(E \ A) ≤
      finrank ℂ ((W ⊓ silent A) ⊔ silent Eᶜ : Submodule ℂ (I → ℂ)) := by
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ silent A) (silent Eᶜ)
  rw [disjoint_iff.mp he, finrank_bot,add_zero] at hu
  have hs := silent_dim Eᶜ
  rw [card_compl] at hs
  rw [card_sdiff_of_subset ha]
  have ha' := card_le_card ha
  have hc := card_le_univ E
  have h := impose W A
  omega
end QGCT.Refinement
