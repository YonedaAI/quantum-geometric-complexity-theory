module

public import QGCT.Masking.QueryProfileExample

/-!
# Recognizing linear phases on the fibres of an input quotient

A quotient up to a linear sign can be certified by maximal absolute
two-point moments on all pairs in each fibre. The unknown phase has a
canonical choice once a linear section is fixed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}


variable {P : Chart n m} {x y z : BitString n}

def RigidPair (f : BooleanFunction n) (x y : BitString n) :=
  ∀ z, (f (shift z x) ^^ f (shift z y)) = (f x ^^ f y)

def Chart.Projective (P : Chart n m) (f : BooleanFunction n) :=
  ∀ x y, P.drop x = P.drop y → RigidPair f x y

def LinearPhase (f : BooleanFunction n) := ∀ x y, f (shift x y) = (f x ^^ f y)

def Chart.phase (P : Chart n m) (f : BooleanFunction n) : BooleanFunction n :=
  fun x => f x ^^ f (P.lift (P.drop x))

theorem Chart.Fixed.projective (h : P.Fixed f) : P.Projective f := by
  intro x y he z
  simp only [h x y he,h (shift z x) (shift z y) (by rw [P.down,P.down,he]),Bool.xor_self]

theorem Chart.phase_rep (P : Chart n m) (f : BooleanFunction n) :
    combine (P.phase f) ((f ∘ P.lift) ∘ P.drop) = f := by
  funext x
  simp [combine,phase]

theorem Chart.Projective.phase_linear (h : P.Projective f) : LinearPhase (P.phase f) := by
  intro x y
  have hx := h x (P.lift (P.drop x)) (P.section_id _).symm y
  have hy := h y (P.lift (P.drop y)) (P.section_id _).symm (P.lift (P.drop x))
  rw [shift_comm y x,shift_comm y (P.lift _)] at hx
  unfold phase
  rw [P.down,P.up]
  exact (show ∀ a b c d e r s : Bool, (a ^^ b) = (d ^^ e) → (b ^^ c) = (r ^^ s) →
    (a ^^ c) = ((d ^^ e) ^^ (r ^^ s)) by decide) _ _ _ _ _ _ _ hx hy

theorem Chart.projective_iff : P.Projective f ↔
    ∃ (l : BooleanFunction n) (u : BooleanFunction m),
      LinearPhase l ∧ combine l (u ∘ P.drop) = f := by
  refine ⟨fun h => ⟨P.phase f,f ∘ P.lift,h.phase_linear,P.phase_rep f⟩,?_⟩
  rintro ⟨l,u,hl,rfl⟩ x y he z
  simp only [combine,Function.comp_apply,P.down,hl _ _,he]
  exact (show ∀ a b c d e : Bool, (((a ^^ b) ^^ d) ^^ ((a ^^ c) ^^ d)) =
    ((b ^^ e) ^^ (c ^^ e)) by decide) _ _ _ _ _

theorem RigidPair.value (h : RigidPair f x y) :
    moment f ![x,y] = 2^n * sign (f x ^^ f y) := by
  simp [moment,Fin.prod_univ_two,← Tagged.sign_xor,h _]

theorem RigidPair.maximal (h : RigidPair f x y) :
    |moment f ![x,y]| = 2^n := by rw [h.value,abs_mul,sign_abs,mul_one,abs_of_pos (by positivity)]

theorem rigid_iff : RigidPair f x y ↔ (2:ℝ)^n ≤ |moment f ![x,y]| := by
  refine ⟨fun h => h.maximal.ge,?_⟩
  intro he z
  simp only [moment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  have hu := uniform (fun a => sign (f (shift a x))*sign (f (shift a y)))
    (by simp [abs_mul,sign_abs]) he z (origin n)
  rw [shift_origin,shift_origin,← Tagged.sign_xor,← Tagged.sign_xor] at hu
  exact (show Function.Injective sign by
    intro a b; cases a <;> cases b <;> norm_num [sign]) hu

end Coherent.Quotients

end QGCT.Masking
