module

public import QGCT.Refinement.Release
public import QGCT.Refinement.Cancellation

/-!
# Agreement sets and tensor powers of a one-bit refinement
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open QGCT.Transport
variable {I J B C : Type*} [Fintype I]

def loops [DecidableEq J] (F G : I → J) := univ.filter (fun i => F i = G i)

lemma in_loops [DecidableEq J] (F G : I → J) (i : I) : i ∈ loops F G ↔ F i = G i :=
  mem_filter.trans (and_iff_right (mem_univ i))

def ascend [DecidableEq B] [LinearOrder C] (π : J → B) (w : J → C) (F G : I → J) :=
  (loops (π ∘ F) (π ∘ G)).filter (fun i => w (F i) < w (G i))

def liftLabels (T : Type*) (f : I → J) : (T → I) → T → J := fun x => f ∘ x

def total (T : Type*) [Fintype T] (w : J → ℤ) (y : T → J) := ∑ i, w (y i)

def loopEquiv (T : Type*) (F G : I → J) :
    {x : T → I // F ∘ x = G ∘ x} ≃ (T → {i // F i=G i}) where
  toFun x i := ⟨x.val i,congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val,funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma loops_card (T : Type*) [Fintype T] [DecidableEq T] [DecidableEq J] (F G : I → J) :
    #(loops (liftLabels T F) (liftLabels T G)) = #(loops F G)^Fintype.card T := by
  have h := Fintype.card_congr (loopEquiv T F G)
  rw [Fintype.card_fun, Fintype.card_subtype, Fintype.card_subtype] at h
  exact h

structure BitSplit (π : J → B) (w : J → ℤ) (F G : I → J) : Prop where
  signs : ∀ i, w (F i) - w (G i) = 1 ∨ w (F i) - w (G i) = -1 ∨ w (F i) - w (G i) = 0
  separates : ∀ i, π (F i) = π (G i) → w (F i) = w (G i) → F i = G i

def delta (π : J → B) (w : J → ℤ) (F G : I → J)
    (i : {i // π (F i) = π (G i)}) := w (F i.val) - w (G i.val)

variable {π : J → B} {w : J → ℤ} {F G : I → J}

theorem BitSplit.delta_zero [DecidableEq J] [DecidableEq B] (h : BitSplit π w F G) :
    freq (delta π w F G) 0 = #(loops F G) := by
  rw [freq,loops,← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact
    { toFun := fun i => ⟨i.val.val,h.separates _ i.val.property (sub_eq_zero.mp i.property)⟩
      invFun := fun i => ⟨⟨i.val,congrArg π i.property⟩,sub_eq_zero.mpr (congrArg w i.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end QGCT.Refinement
