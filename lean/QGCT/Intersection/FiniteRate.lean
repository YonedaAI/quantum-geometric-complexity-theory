module

public import QGCT.Intersection.WheelLower
public import QGCT.Intersection.FiniteUpper

/-!
# Matching order of the finite-size rank obstruction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

theorem finite_constant {n : ℕ} (hδ : 0 ≤ δ)
    (h : Real.sqrt (n / 3 : ℕ)*(sharp^2-δ^2) ≤ 2) :
    Real.sqrt n * (sharp-δ) ≤ 5 := by
  by_cases hn : n < 30
  · have ht : Real.sqrt n ≤ 6 := by
      rw [Real.sqrt_le_iff]
      have hh : (n:ℝ) < 30 := by exact_mod_cast hn
      constructor <;> linarith
    nlinarith [Real.sqrt_nonneg n,sharp_bounds.2]
  by_cases hs : sharp ≤ δ
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by linarith)).trans (by norm_num)
  let k := n/3
  have he : 25*(n:ℝ) ≤ 81*(k:ℝ) := by
    have hh : 25*n ≤ 81*k := by unfold k; omega
    exact_mod_cast hh
  have ht : Real.sqrt n ≤ (9/5)*Real.sqrt k := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]⟩
  have hu : 73/100*(sharp-δ) ≤ sharp^2-δ^2 := by
    nlinarith [sharp_bounds.1]
  have hv := mul_le_mul_of_nonneg_right ht (show 0 ≤ sharp-δ by linarith)
  have hw := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg (k:ℝ))
  change Real.sqrt (k:ℝ)*(sharp^2-δ^2) ≤ 2 at h
  linarith only [hv,hw,h]

theorem finite_lower [FiniteDimensional 𝕜 H] {X : Type*} [Fintype X] [Nonempty X]
    (L : ProjectiveLift X 𝕜 H δ) {c : ℕ} (hz : L.rank ∅ = 0) (hc : 0 < c)
    (hf : ∀ A : Set X, A.Nonempty → L.rank A = c) :
    sharp - 5/Real.sqrt (Fintype.card X) ≤ δ := by
  have hp : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos (α:=X)
  rw [sub_le_comm,le_div_iff₀ (Real.sqrt_pos.mpr hp),mul_comm]
  exact finite_constant L.nonneg (wheel_lower L hz hc hf)

/-- The two constants are uniform in the size of the ground set. -/
theorem finite_rate (X : Type) [Fintype X] [Nonempty X] :
    (∃ L : ProjectiveLift X ℝ (Indicator.Ambient X)
      (sharp - 1/(50*Real.sqrt (Fintype.card X))),
      (∀ A, L.rank A = if A.Nonempty then 1 else 0) ∧
      finrank ℝ (Indicator.Ambient X) = Fintype.card X + 1) ∧
    (∀ {𝕂 E : Type} [RCLike 𝕂] [NormedAddCommGroup E] [InnerProductSpace 𝕂 E]
       [FiniteDimensional 𝕂 E] {d : ℝ} (L : ProjectiveLift X 𝕂 E d) {c : ℕ},
       L.rank ∅ = 0 → 0 < c → (∀ A : Set X, A.Nonempty → L.rank A = c) →
       sharp - 5/Real.sqrt (Fintype.card X) ≤ d) :=
  ⟨Indicator.finite_upper X,fun {_ _} _ _ _ _ {_} L {_} hz hc hf => finite_lower L hz hc hf⟩
end QGCT.Intersection
