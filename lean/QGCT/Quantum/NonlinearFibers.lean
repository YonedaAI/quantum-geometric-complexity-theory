module

public import QGCT.Quantum.NonlinearTranslation

/-!
# Balanced affine traces and quarter-sized controlling fibers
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

def fiber (P : (I → Bool) → Bool) (b : Bool) :=
  univ.filter fun x => P x = b

@[simp] lemma fiber_iff : x ∈ fiber P b ↔ P x = b := by simp [fiber]

def Heavy (P : (I → Bool) → Bool) (b : Bool) :=
  volume I ≤ 4*(fiber P b).card

def Frozen (P : (I → Bool) → Bool) (b : Bool) (Q : (I → Bool) → Bool) :=
  ∀ x y, P x = b → P y = b → Q x = Q y

lemma Heavy.exists (h : Heavy P b) : ∃ x, P x = b := by
  unfold Heavy at h
  have hp : 0 < (fiber P b).card := by have := volume_pos I;omega
  obtain ⟨x,hx⟩ := card_pos.mp hp
  exact ⟨x,fiber_iff.mp hx⟩

/-- A frozen affine output on a full fiber of another affine trace
is globally determined by that trace. -/
lemma Frozen.unary (h : Frozen P b Q) (hp : Affine P) (hq : Affine Q)
    (hb : Heavy P b) : Unary P Q := by
  obtain ⟨z,hz⟩ := hb.exists
  intro x y he
  apply (hq.equiv x y (shift x z)).mp
  have h₁ : P (shift x (shift x z)) = b := by rw [cancel,hz]
  exact h _ _ h₁ ((hp _ _ _ he).symm.trans h₁)

lemma Affine.half (hp : Affine P) (hn : ¬Constant P) (b : Bool) :
    volume I ≤ 2*(fiber P b).card := by
  unfold Constant at hn
  push Not at hn
  obtain ⟨x,y,hxy⟩ := hn
  let s := shift x y
  have diff (z : I → Bool) : P (shift z s) ≠ P z := by
    have h : shift y (shift x z) = shift z s := by
      funext j
      simp only [s,shift]
      cases x j <;> cases y j <;> cases z j <;> rfl
    simpa only [h,cancel] using mt (hp.equiv y x (shift x z)).mp hxy.symm
  have h : (fiber P b)ᶜ.card ≤ (fiber P b).card := by
    apply card_le_card_of_injOn (fun z => shift z s)
    · intro z hz
      have he := diff z
      have hz' := mt fiber_iff.mpr (mem_compl.mp hz)
      apply fiber_iff.mpr
      dsimp only
      cases hx : P z <;> cases hy : P (shift z s) <;> cases b <;> simp_all
    exact (show Function.Involutive (fun z => shift z s) from fun _ => cancel' _ s).injective.injOn
  rw [card_compl] at h
  unfold volume
  omega

end QGCT.Quantum.Nonlinear
