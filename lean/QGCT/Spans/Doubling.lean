module

public import QGCT.Spans.Catalog

/-!
# A new direction doubles the number of local patterns
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def shifted (R : Finset (BitString n)) (g : BooleanFunction n) (a : Word R) : Word R :=
  fun x => g x.val ^^ a x

theorem doubled (h : ¬ C.Fits R g) :
    2*count C R ≤ count (extend C g) R := by
  let T := catalog C R
  have h₁ : T ⊆ catalog (extend C g) R := contain R (retain C g)
  have h₂ : T.image (shifted R g) ⊆ catalog (extend C g) R := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := (represented (C := C) (R := R) (a := b)).mp hb
    exact represented.mpr ⟨_,(extend C g).closed (adjoin C g) (retain C g hu),rfl⟩
  have hd : Disjoint T (T.image (shifted R g)) := by
    apply disjoint_left.mpr
    intro a ha hprev
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hprev
    obtain ⟨u,hu,hu'⟩ := (represented (C := C) (R := R) (a := b)).mp hb
    obtain ⟨v,hv,he⟩ := (represented (C := C) (R := R) (a := shifted R g b)).mp ha
    rw [← hu'] at he
    apply h
    refine ⟨_,C.closed hv hu,fun x hx => ?_⟩
    have hx' : v x = (g x ^^ u x) := congrFun he ⟨x,hx⟩
    simp [plus,hx']
  have hi : Function.Injective (shifted R g) := by
    intro a b hab
    funext y
    have hh : (g y.val ^^ a y) = (g y.val ^^ b y) := congrFun hab y
    simpa using hh
  have hh := card_le_card (union_subset h₁ h₂)
  rw [card_union_of_disjoint hd,card_image_of_injective _ hi,← two_mul] at hh
  exact hh

def depth (C : Code n) (R : Finset (BitString n)) := Nat.log 2 (count C R)

theorem depth_le (C : Code n) (R : Finset (BitString n)) :
    depth C R ≤ R.card := by
  have h := Nat.log_mono_right (b := 2) (bounded C R)
  rw [Nat.log_pow (by decide : 1 < 2)] at h
  exact h

theorem depth_mono (R : Finset (BitString n)) (h : C.words ⊆ D.words) :
    depth C R ≤ depth D R := Nat.log_mono_right (increasing R h)

theorem deeper (h : ¬ C.Fits R g) :
    depth C R + 1 ≤ depth (extend C g) R := by
  have he := Nat.log_mono_right (b := 2) (doubled h)
  rw [mul_comm,Nat.log_mul_base (by decide : 1 < 2) (positive C R).ne'] at he
  exact he

end QGCT.Spans
