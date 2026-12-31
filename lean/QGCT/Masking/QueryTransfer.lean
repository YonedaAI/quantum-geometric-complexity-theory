module

public import QGCT.Masking.QuerySeparation

/-!
# Finite robust circuit and price transfer for arbitrary Boolean tables

Below the coherent error threshold, a target with a cheap comparison
is reconstructed exactly by a majority of translated and possibly
complemented hypotheses. Neither table needs a degree promise.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch
open scoped Classical

namespace Coherent

variable {n t B s : ℕ} {f g : BooleanFunction n} {ε : ℝ}

theorem Close.symm (h : Close f g t ε) : Close g f t ε := by
  intro Z _ x hx U A hs hA
  rw [abs_sub_comm]
  exact h Z x hx U A hs hA

theorem size_certificate (hB : 0 < B) (hr : Resolves n B t) (hs : 6*(n+1) ≤ s)
    (hf : reconstruction n B s < size f) :
    ∃ E : Experiment n t, Certifies B f (Moments.Small s) E := by
  apply (Amplifier.separate (small_card n s) (Amplifier.character_small hs) hB hr f).resolve_left
  rintro ⟨v,rfl⟩
  exact hf.not_ge (ensemble_bound v)

theorem price_certificate (hB : 0 < B) (hr : Resolves n B t) (hs : 6*(n+1) ≤ s)
    (hf : reconstruction n B s < batchSize f) :
    ∃ E : Experiment n t, Certifies B f (Cheap s) E := by
  apply (Amplifier.separate (H := Cheap s) (class_card n s)
    (Amplifier.character_cheap hs) hB hr f).resolve_left
  rintro ⟨v,rfl⟩
  exact hf.not_ge (Nat.ceil_le.mpr (batch_ensemble v))

theorem Close.size_bound (h : Close f g t ε) (hB : 0 < B) (hr : Resolves n B t)
    (he : 2*ε*2^n ≤ (B:ℝ)^2) (hs : 6*(n+1) ≤ s) (hg : size g ≤ s) :
    size f ≤ reconstruction n B s := by
  by_contra! hf
  obtain ⟨_,hE⟩ := size_certificate hB hr hs hf
  exact hE.excludes hg he h

theorem Close.price_bound (h : Close f g t ε) (hB : 0 < B) (hr : Resolves n B t)
    (he : 2*ε*2^n ≤ (B:ℝ)^2) (hs : 6*(n+1) ≤ s) (hg : batchSize g ≤ s) :
    batchSize f ≤ reconstruction n B s := by
  by_contra! hf
  obtain ⟨_,hE⟩ := price_certificate hB hr hs hf
  exact hE.excludes (Nat.ceil_le.mp hg) he h

/-- A uniform finite loss bound with no optimization over test families. -/
theorem Close.transfer (h : Close f g t ε) (hB : 0 < B) (hr : Resolves n B t)
    (he : 2*ε*2^n ≤ (B:ℝ)^2) :
    size f ≤ reconstruction n B (size g + 6*(n+1)) ∧
    batchSize f ≤ reconstruction n B (batchSize g + 6*(n+1)) :=
  ⟨h.size_bound hB hr he (Nat.le_add_left _ _) (Nat.le_add_right _ _),
    h.price_bound hB hr he (Nat.le_add_left _ _) (Nat.le_add_right _ _)⟩

end Coherent

end QGCT.Masking
