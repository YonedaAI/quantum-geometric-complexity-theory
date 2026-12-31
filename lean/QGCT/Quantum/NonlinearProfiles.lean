module

public import QGCT.Quantum.NonlinearTied

/-!
# All affine signals frozen on one heavy fiber fit in two bits
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical

variable [Fintype I]

/-- The entire family of affine signals controlled by one specified value of a bit. -/
def Profile (P : (I → Bool) → Bool) (b : Bool) :=
  {Q : (I → Bool) → Bool // Affine Q ∧ Heavy P b ∧ Frozen P b Q}

def profile (P : (I → Bool) → Bool) (b : Bool) (x : I → Bool) : Profile P b → Bool :=
  fun Q => Q.val x

abbrev Values (P : (I → Bool) → Bool) (b : Bool) := Set.range (profile P b)

omit [Fintype I] in
lemma profileShift (a : Affine Q) (h : Frozen P b Q)
    {x y u v : I → Bool} (hu : P u = b) (hv : P v = b)
    (e : shift x u = shift y v) : Q x = Q y := by
  apply (a.equiv x y v).mp
  have he := a u v x (h _ _ hu hv)
  rw [shift_comm u,shift_comm v,e] at he
  exact he.symm

lemma profile_small (P : (I → Bool) → Bool) (b : Bool) :
    Fintype.card (Values P b) ≤ 4 := by
  by_cases hh : Heavy P b
  · let f := fun a : (Values P b) × ↥(fiber P b) => shift a.1.property.choose a.2.val
    have hi : Function.Injective f := by
      rintro ⟨p,u⟩ ⟨q,v⟩ e
      change shift p.property.choose u.val = shift q.property.choose v.val at e
      have he : p = q := by
        apply Subtype.ext
        rw [← p.property.choose_spec,← q.property.choose_spec]
        funext Q
        exact profileShift Q.property.1 Q.property.2.2 (fiber_iff.mp u.property)
          (fiber_iff.mp v.property) e
      subst q
      have he' := congrArg (shift p.property.choose) e
      simp only [cancel] at he'
      rw [show u = v from Subtype.ext he']
    have h := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_prod,Fintype.card_coe] at h
    obtain ⟨z,hz⟩ := hh.exists
    exact Nat.le_of_mul_le_mul_right (h.trans hh) (card_pos.mpr ⟨z,fiber_iff.mpr hz⟩)
  have h : Subsingleton (Values P b) := by
    constructor
    intro p q
    apply Subtype.ext
    funext Q
    exact False.elim (hh Q.property.2.1)
  exact (Fintype.card_le_one_iff_subsingleton.mpr h).trans (by decide)


end QGCT.Quantum.Nonlinear
