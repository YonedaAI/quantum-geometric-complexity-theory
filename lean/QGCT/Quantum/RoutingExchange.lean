module

public import QGCT.Quantum.RoutingOrder

/-!
# A directed three-arc exchange preserves a single tour

After changing three successors, the new orbit first reaches y
and then x. It now contains all three reconnected paths.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}

/-- Place the three borrowed successors in the cyclic order a,x,y. -/
theorem exchange (o : Order π a) (hx : x ≠ a) (hy : y ≠ a) (hxy : o.pos x < o.pos y) :
    ∃ ρ : Perm (Fin m), ρ.IsCycleOn Set.univ ∧
      ρ a = π x ∧ ρ x = π y ∧ ρ y = π a ∧
      ∀ p, p ≠ a → p ≠ x → p ≠ y → ρ p = π p := by
  let ρ := π * swap a x * swap x y
  have ne : x ≠ y := fun e => hxy.ne (congrArg _ e)
  have ha : ρ a = π x := by
    simp [ρ,Perm.mul_apply,swap_apply_of_ne_of_ne hx.symm hy.symm]
  have hx' : ρ x = π y := by
    simp [ρ,Perm.mul_apply,swap_apply_of_ne_of_ne hy ne.symm]
  have hy' : ρ y = π a := by simp [ρ,Perm.mul_apply]
  have he (p) (na : p ≠ a) (nx : p ≠ x) (ny : p ≠ y) : ρ p = π p := by
    simp [ρ,Perm.mul_apply,swap_apply_of_ne_of_ne nx ny,swap_apply_of_ne_of_ne na nx]
  refine ⟨ρ,⟨ρ.bijective.bijOn_univ,?_⟩,ha,hx',hy',he⟩
  let P := ρ.SameCycle a
  have hxa := o.before hx
  have hya := o.before hy
  have h₁ : P (π x) := ha ▸ (show P (ρ a) from Perm.SameCycle.rfl.apply_right)
  have h₂ : P y := by
    have hn := o.next hx
    refine o.segment P h₁ (by omega) ?_
    intro t ht ht' hp
    have ht₁ : t ≠ a := fun e => (by subst t; omega)
    have ht₂ : t ≠ x := fun e => (by subst t; omega)
    have ht₃ : t ≠ y := fun e => (by subst t; omega)
    rw [← he t ht₁ ht₂ ht₃]
    exact Perm.SameCycle.apply_right hp
  have h₃ : P (π a) := hy' ▸ (show P (ρ y) from Perm.SameCycle.apply_right h₂)
  have h₄ : P x := by
    have := o.start
    refine o.segment P h₃ (by omega) ?_
    intro t ht ht' hp
    have ht₁ : t ≠ a := fun e => (by subst t; omega)
    have ht₂ : t ≠ x := fun e => (by subst t; omega)
    have ht₃ : t ≠ y := fun e => (by subst t; omega)
    rw [← he t ht₁ ht₂ ht₃]
    exact Perm.SameCycle.apply_right hp
  have h₅ : P (π y) := hx' ▸ (show P (ρ x) from Perm.SameCycle.apply_right h₄)
  have all (p) : P p := by
    refine o.segment P h₃ (by rw [o.start];omega) ?_
    intro t _ _ ht
    by_cases ea : t = a
    · exact ea.symm ▸ h₃
    by_cases ex : t = x
    · exact ex.symm ▸ h₁
    by_cases ey : t = y
    · exact ey.symm ▸ h₅
    rw [← he t ea ex ey]
    exact Perm.SameCycle.apply_right ht
  exact fun u _ v _ => (all u).symm.trans (all v)

end QGCT.Quantum.Routing
