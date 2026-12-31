module

public import QGCT.Cuts.Capacity

/-!
# A quadratic sum or one exceptional projection event
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

theorem Probes.dichotomy (h : Probes U x F) (v : Finset X → ℝ) :
    (U.card:ℝ)^2 * (v {x} - v U) ≤ 100 * ∑ B ∈ U.powerset, ∑ E ∈ F, jump v B E ∨
      ∃ B ⊆ U, ∃ D ∈ F, (¬ Rich U x F ∨ ¬ Typical U B D) ∧
        (U.card:ℝ)^2 * (v {x} - v U) ≤ 8 * (U.card:ℝ)^3 * jump v B D := by
  by_cases hv : v {x} ≤ v U
  · left
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (U.card:ℝ)) (sub_nonpos.mpr hv)
    exact hn.trans (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => jump_nonneg _ _ _))
  have hu : (0:ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr ⟨x,h.inside⟩)
  let δ := (v {x} - v U) / (8*U.card)
  have hd : 0 < δ := div_pos (sub_pos.mpr (lt_of_not_ge hv)) (by positivity)
  have he : v {x} - v U = 8 * U.card * δ := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity)]
  by_cases ht : ∀ B ⊆ U, ∀ D ∈ F, δ < jump v B D → Rich U x F ∧ Typical U B D
  · exact Or.inl (Bound.quadratic ⟨h,hd,he,ht⟩)
  simp only [not_forall,exists_prop] at ht
  obtain ⟨B,hb,D,hD,hh,hn⟩ := ht
  refine Or.inr ⟨B,hb,D,hD,not_and_or.mp hn,?_⟩
  rw [he,show (U.card:ℝ)^2 * (8 * U.card * δ) = 8 * (U.card:ℝ)^3 * δ by ring]
  exact mul_le_mul_of_nonneg_left hh.le (by positivity)

theorem Probes.bound (h : Probes U x F) (v : Finset X → ℝ) (C : ℝ)
    (hu : ∑ B ∈ U.powerset, ∑ E ∈ F, jump v B E ≤ C)
    (hr : ∀ B ⊆ U, ∀ D ∈ F, ¬ Rich U x F → (U.card:ℝ)^3 * jump v B D ≤ C)
    (ha : ∀ B ⊆ U, ∀ D ∈ F, ¬ Typical U B D → (U.card:ℝ)^3 * jump v B D ≤ C) :
    (U.card:ℝ)^2 * (v {x} - v U) ≤ 100*C := by
  have hc : 0 ≤ C := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => jump_nonneg _ _ _).trans hu
  rcases h.dichotomy v with h₁|⟨B,hb,D,hd,he,hh⟩
  · linarith
  have hh' := he.elim (hr B hb D hd) (ha B hb D hd)
  linarith

end QGCT.Cuts
