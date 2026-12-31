module

public import QGCT.Quantum.RoutingOrder

/-!
# Two interlacing transpositions preserve a spanning tour

Starting in the order a,x,y,z, interchange the successors of a and y, then those of x and z. The reconnected orbit now passes through a,z,y,x.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}


variable {z : Fin m}

theorem weave (o : Order π a) (hz : z ≠ a)
    (hxy : o.pos x < o.pos y) (hyz : o.pos y < o.pos z) :
    ∃ ρ : Perm (Fin m), ρ.IsCycleOn Set.univ ∧
      ρ a = π y ∧ ρ x = π z ∧ ρ y = π a ∧ ρ z = π x ∧
      ∀ p, p ≠ a → p ≠ x → p ≠ y → p ≠ z → ρ p = π p := by
  let ρ := π * swap a y * swap x z
  have hza := o.before hz
  have hx : x ≠ a := fun e => (by subst x;omega)
  have hy : y ≠ a := fun e => (by subst y;omega)
  have xy : x ≠ y := fun e => hxy.ne (congrArg _ e)
  have yz : y ≠ z := fun e => hyz.ne (congrArg _ e)
  have ha : ρ a = π y := by
    simp [ρ,Perm.mul_apply,swap_apply_of_ne_of_ne hx.symm hz.symm]
  have hx' : ρ x = π z := by
    simp [ρ,Perm.mul_apply,swap_apply_of_ne_of_ne hz yz.symm]
  have hy' : ρ y = π a := by
    simp [ρ,Perm.mul_apply,swap_apply_of_ne_of_ne xy.symm yz]
  have hz' : ρ z = π x := by
    simp [ρ,Perm.mul_apply,swap_apply_of_ne_of_ne hx xy]
  have he (p) (na : p ≠ a) (nx : p ≠ x) (ny : p ≠ y) (nz : p ≠ z) : ρ p = π p := by
    simp [ρ,Perm.mul_apply,swap_apply_of_ne_of_ne nx nz,swap_apply_of_ne_of_ne na ny]
  refine ⟨ρ,⟨ρ.bijective.bijOn_univ,?_⟩,ha,hx',hy',hz',he⟩
  let P := ρ.SameCycle a
  have spread (p) (hp : P p) (q : Fin m) (hq : o.pos p ≤ o.pos q)
      (nx : o.pos x < o.pos p ∨ o.pos q ≤ o.pos x)
      (ny : o.pos y < o.pos p ∨ o.pos q ≤ o.pos y)
      (nz : o.pos z < o.pos p ∨ o.pos q ≤ o.pos z) : P q := by
    refine o.segment P hp hq ?_
    intro t ht ht' h
    have hl := o.last
    have hb := o.bound q
    have ht₁ : t ≠ a := fun e => (by subst t; omega)
    have ht₂ : t ≠ x := fun e => (by subst t; omega)
    have ht₃ : t ≠ y := fun e => (by subst t; omega)
    have ht₄ : t ≠ z := fun e => (by subst t; omega)
    rw [← he t ht₁ ht₂ ht₃ ht₄]
    exact Perm.SameCycle.apply_right h
  have := o.start
  have := o.next hx
  have := o.next hy
  have := o.next hz
  have h₁ : P (π y) := ha ▸ (show P (ρ a) from Perm.SameCycle.rfl.apply_right)
  have h₂ := spread _ h₁ z (by omega) (by omega) (by omega) (by omega)
  have h₃ : P (π x) := hz' ▸ (show P (ρ z) from Perm.SameCycle.apply_right h₂)
  have h₄ := spread _ h₃ y (by omega) (by omega) (by omega) (by omega)
  have h₅ : P (π a) := hy' ▸ (show P (ρ y) from Perm.SameCycle.apply_right h₄)
  have h₆ := spread _ h₅ x (by omega) (by omega) (by omega) (by omega)
  have h₇ : P (π z) := hx' ▸ (show P (ρ x) from Perm.SameCycle.apply_right h₆)
  have all (p) : P p := by
    by_cases e₁ : o.pos p ≤ o.pos x
    · exact spread _ h₅ p (by omega) (by omega) (by omega) (by omega)
    by_cases e₂ : o.pos p ≤ o.pos y
    · exact spread _ h₃ p (by omega) (by omega) (by omega) (by omega)
    by_cases e₃ : o.pos p ≤ o.pos z
    · exact spread _ h₁ p (by omega) (by omega) (by omega) (by omega)
    exact spread _ h₇ p (by omega) (by omega) (by omega) (by omega)
  exact fun u _ v _ => (all u).symm.trans (all v)

end QGCT.Quantum.Routing
