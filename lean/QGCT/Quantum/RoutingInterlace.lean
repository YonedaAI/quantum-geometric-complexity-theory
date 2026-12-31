module

public import QGCT.Quantum.RoutingGaps
public import QGCT.Quantum.RoutingWeave

/-!
# Interlacing excludes mutual substitutions

If positions on opposite sides of an overlap point can exchange both of their successors, interlacing produces a competing tour omitting the addressed arc.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}

variable {A : Fin m → Fin m → Prop}

open scoped Classical

variable {z : Fin m}

def paired (A : Fin m → Fin m → Prop) (π : Perm (Fin m)) (x y : Fin m) :=
  A x (π y) ∧ A y (π x)

lemma paired.symm (h : paired A π x y) : paired A π y x := ⟨h.2,h.1⟩

namespace Forced

variable (h : Forced A a b π) (o : Order π a)
include h o

theorem separate (hy : y ∈ overlap A a b π) (hz : z ≠ a)
    (hxy : o.pos x < o.pos y) (hyz : o.pos y < o.pos z) :
    ¬ paired A π x z := by
  obtain ⟨hya,hb,ha⟩ := mem_overlap.mp hy
  intro e
  obtain ⟨ρ,hρ,ra,rx,ry,rz,hr⟩ := weave o hz hxy hyz
  apply hya
  apply π.injective
  rw [← ra,h.step]
  refine h.needed ρ hρ (fun p hp => ?_)
  by_cases hp₁ : p = a
  · rwa [hp₁,ra]
  by_cases hp₂ : p = x
  · rw [hp₂,rx]
    exact e.1
  by_cases hp₃ : p = y
  · rwa [hp₃,ry,h.step]
  by_cases hp₄ : p = z
  · rw [hp₄,rz]
    exact e.2
  exact False.elim (hp (hr p hp₁ hp₂ hp₃ hp₄))

/-- Each non-root position can exchange with at most one point
of the overlap to the left and at most one to the right. A partner on
either side requires a corresponding hole at the addressed arc. -/
theorem paired_deficit (hx : x ≠ a) :
    ((overlap A a b π).filter (paired A π x)).card ≤
    (if ¬ A x b then 1 else 0) + (if ¬ A a (π x) then 1 else 0) := by
  let T := (overlap A a b π).filter (paired A π x)
  have L (y z : Fin m) (hy : y ∈ T) (hz : z ∈ T)
      (lt : o.pos y < o.pos z) (lz : o.pos z < o.pos x) : False :=
    h.separate o (mem_filter.mp hz).1 hx lt lz (mem_filter.mp hy).2.symm
  have R (y z : Fin m) (hy : y ∈ T) (hz : z ∈ T)
      (lt : o.pos y < o.pos z) (ry : ¬ o.pos y < o.pos x) : False := by
    have ne : o.pos x ≠ o.pos y := by
      intro e
      obtain rfl := o.inj e
      exact h.absent x hx (mem_filter.mp hy).2.1
    exact h.separate o (mem_filter.mp hy).1 (mem_overlap.mp (mem_filter.mp hz).1).1
      (by omega) lt (mem_filter.mp hz).2
  let P := fun y => o.pos y < o.pos x
  have hl : (T.filter P).card ≤ 1 := by
    refine card_le_one.mpr (fun y hy z hz => ?_)
    obtain ⟨hy,ly⟩ := mem_filter.mp hy
    obtain ⟨hz,lz⟩ := mem_filter.mp hz
    exact o.inj (le_antisymm (le_of_not_gt fun e => L z y hz hy e ly)
      (le_of_not_gt fun e => L y z hy hz e lz))
  have hr : (T.filter fun y => ¬ P y).card ≤ 1 := by
    refine card_le_one.mpr (fun y hy z hz => ?_)
    obtain ⟨hy,ry⟩ := mem_filter.mp hy
    obtain ⟨hz,rz⟩ := mem_filter.mp hz
    exact o.inj (le_antisymm (le_of_not_gt fun e => R z y hz hy e rz)
      (le_of_not_gt fun e => R y z hy hz e ry))
  change T.card ≤ _
  rw [← card_filter_add_card_filter_not (s := T) P]
  refine Nat.add_le_add ?_ ?_
  · split
    · exact hl
    next e =>
      rw [nonpos_iff_eq_zero,card_eq_zero]
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨hyt,ly⟩ := mem_filter.mp hy
      obtain ⟨hyo,hp⟩ := mem_filter.mp hyt
      obtain ⟨hya,_,ha⟩ := mem_overlap.mp hyo
      exact h.earlier o hya hx ha (not_not.mp e) (Nat.le_of_lt ly) hp.2
  · split
    · exact hr
    next e =>
      rw [nonpos_iff_eq_zero,card_eq_zero]
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨hyt,ry⟩ := mem_filter.mp hy
      obtain ⟨hyo,hp⟩ := mem_filter.mp hyt
      obtain ⟨hya,hb,_⟩ := mem_overlap.mp hyo
      exact h.earlier o hx hya (not_not.mp e) hb (le_of_not_gt ry) hp.1

end Forced

end QGCT.Quantum.Routing
