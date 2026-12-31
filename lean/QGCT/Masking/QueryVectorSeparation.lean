module

public import QGCT.Masking.QueryVectorComponents

/-!
# Protection on every extension forces large distance on each scalar component
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

variable {r : ℕ} {φ : BitString j → BitString n}
    {L : Set (BooleanFunction j)} {π : BooleanFunction j} {U : Payload j}
    {T : BitString d → Payload j} {J : Encoder n j}

theorem extend_distance (φ : BitString j → BitString n) (f : BooleanFunction j)
    (g : BooleanFunction n) : Noise.edits (Function.extend φ f g) g ≤ Noise.edits f (g ∘ φ) := by
  apply le_trans _ (card_image_le (s:=differenceSet (g ∘ φ) f) (f:=φ))
  apply card_le_card
  intro x hx
  by_contra hn
  apply (mem_filter.mp hx).2
  by_cases he : ∃ a, φ a = x
  · let a := Classical.choose he
    have ha : φ a = x := Classical.choose_spec he
    rw [Function.extend,dite_eq_left he]
    by_contra ht
    exact hn (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by
      rw [Function.comp_apply,ha]
      exact ht⟩,ha⟩)
  exact Function.extend_apply' f g x he

theorem Protected.restriction (h : Protected φ L k r U) (hφ : Function.Injective φ)
    (hπ : π∈L) (g : BooleanFunction n) (he : Noise.edits (π ∘ U) (g ∘ φ) ≤ r) :
    k < size g ∧ (k:ℝ) < maximumPrice {g} := by
  let f := Function.extend φ (π ∘ U) g
  have ht : f ∘ φ = π ∘ U := funext (hφ.extend_apply (π ∘ U) g)
  apply h π hπ f ht (origin n) false g
  rw [show Variant f (origin n) false = f by funext x;simp [Variant]]
  exact (extend_distance φ (π ∘ U) g).trans he

theorem Protected.weight (h : Protected φ L k r U) (hφ : Function.Injective φ)
    (hπ : π∈L) (hk : 0<k) : r < Noise.weight (π ∘ U) := by
  by_contra! hh
  have he : Noise.edits (π ∘ U) (Noise.emptyTable n ∘ φ) ≤ r := by
    simpa [Noise.edits,Noise.emptyTable,Noise.weight] using hh
  exact (h.restriction hφ hπ _ he).1.not_ge ((zero_size n).trans hk)

/-- A binary linear space of vector payloads. Protection is required of
all nonzero parameter values and of all permitted postprocessings. -/
structure SpaceOf (φ : BitString j → BitString n) (L : Set (BooleanFunction j))
    (k r : ℕ) (T : BitString d → Payload j) : Prop where
  linear : Additive T
  safe : ∀ x, x ≠ origin d → Protected φ L k r (T x)

theorem SpaceOf.diff (h : SpaceOf φ L k r T) {x y : BitString d} (he : x≠y) :
    Protected φ L k r (add (T x) (T y)) := by
  rw [← h.linear x y]
  exact h.safe _ (mt (Noise.shift_to_zero x y).mp he)

theorem SpaceOf.separated (h : SpaceOf φ L k r T) (hφ : Function.Injective φ)
    (hπ : π∈L) (hp : Component π) (hk : 0<k) {x y : BitString d} (he : x≠y) :
    r < Noise.edits (π ∘ T x) (π ∘ T y) := by
  have hh := (h.diff he).weight hφ hπ hk
  have hb (a b : Bool) : (a ^^ b) = true ↔ a≠b := by cases a <;> cases b <;> decide
  simpa only [Noise.weight,Noise.edits,Function.comp_apply,add,hp.1 _ _,hb] using hh

theorem SpaceOf.injective (h : SpaceOf φ L k r T) (hφ : Function.Injective φ)
    (hπ : π∈L) (hp : Component π) (hk : 0<k) : Function.Injective T := by
  intro x y he
  by_contra hn
  have hh := h.separated hφ hπ hp hk hn
  simp [he,Noise.edits] at hh

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
