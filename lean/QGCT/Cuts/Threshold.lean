module

public import QGCT.Locality.Optimal

/-!
# A finite cut inequality without submodularity
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

structure Probes (U : Finset X) (x : X) (F : Finset (Finset X)) : Prop where
  inside : x ∈ U
  oriented : ∀ D ∈ F, D ⊆ U ∧ x ∈ D
  separates : ∀ y ∈ U, y ≠ x → ∃ D ∈ F, y ∉ D

def cutting (F : Finset (Finset X)) (B : Finset X) := F.filter fun D => ¬ B ⊆ D

def Rich (U : Finset X) (x : X) (F : Finset (Finset X)) :=
  10 ≤ U.card ∧ ∀ B ⊆ U, x ∈ B → 3*U.card < 7*B.card →
    U.card ≤ 5*(cutting F B).card

def Typical (U B D : Finset X) :=
  3*U.card < 7*B.card ∧ 7*B.card < 4*U.card ∧ 7*D.card < 4*U.card ∧ 7*(B ∩ D).card < 2*U.card

def jump (v : Finset X → ℝ) (B D : Finset X) := max (v (B ∩ D) - v B) 0

theorem jump_nonneg (v : Finset X → ℝ) (B D : Finset X) : 0 ≤ jump v B D :=
  le_max_right _ _

def Green (U : Finset X) (v : Finset X → ℝ) (δ : ℝ) (B : Finset X) :=
  v B + B.card*δ ≤ v U + 4*U.card*δ

structure Bound (U : Finset X) (x : X) (F : Finset (Finset X))
    (v : Finset X → ℝ) (δ : ℝ) : Prop extends Probes U x F where
  pos : 0 < δ
  gap : v {x} - v U = 8*U.card*δ
  ordinary : ∀ B ⊆ U, ∀ D ∈ F, δ < jump v B D → Rich U x F ∧ Typical U B D

namespace Bound

variable (h : Bound U x F v δ)

include h

theorem size : 0 < U.card := card_pos.mpr ⟨x,h.inside⟩

theorem origin : Green U v δ U := by
  unfold Green
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) h.pos.le]

theorem red : ¬ Green U v δ {x} := by
  unfold Green
  rw [card_singleton,Nat.cast_one]
  linarith [h.gap,h.pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) h.pos.le]

theorem first (hD : D ∈ F) : v D ≤ v U + δ := by
  have hd := (h.oriented D hD).1
  by_contra! hh
  have hx : δ < jump v U D := by
    unfold jump
    rw [inter_eq_right.mpr hd]
    exact lt_max_of_lt_left (by linarith)
  have he := (h.ordinary _ (Subset.refl U) _ hD hx).2.2.1
  omega

theorem probe_green (hD : D ∈ F) : Green U v δ D := by
  have he : (1:ℝ) ≤ U.card := by exact_mod_cast h.size
  have hs : (D.card:ℝ) ≤ U.card := by exact_mod_cast card_le_card (h.oriented D hD).1
  unfold Green
  linarith [h.first hD,mul_le_mul_of_nonneg_right hs h.pos.le,
    mul_le_mul_of_nonneg_right he h.pos.le,h.pos]

end Bound

end QGCT.Cuts
