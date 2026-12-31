module

public import QGCT.Quantum.SatNeighborBill

/-!
# The public-control adversary bound for coherent Boolean signals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {n L : ℕ} {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
    {P Q : Finset (BitString n)}
variable {I : Type} [Fintype I] {θ : BitString n → I}
    {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z} {T : ℕ} {δ : ℝ}
    {l : ℕ → A → I → ℕ}
namespace Process

/-- The transcript θ may control every operation other than the specified
oracle. The oracle itself is charged using the formulas on θ-fibers. -/
structure Public (D : Process (BitString n) A Z) (θ : BitString n → I) (T : ℕ) : Prop where
  start : ∀ x y, θ x = θ y → D.start x = D.start y
  layer : ∀ t < T, ∀ x y, θ x = θ y → D.layer t x = D.layer t y
  test : ∀ x y, θ x = θ y → D.test x = D.test y

def Separates (D : Process (BitString n) A Z) (T : ℕ) (f : BooleanFunction n) (δ : ℝ) :=
  ∀ x y, f x ≠ f y → δ ≤ |D.accept T x - D.accept T y|

variable {f : BooleanFunction n}

omit [Fintype I] in
theorem measured (hd : 0 ≤ δ) (hg : D.Separates T f δ)
    (ht : ∀ x y, θ x = θ y → D.test x = D.test y) :
    (drift f - drift θ) * 2^n * separation δ ≤ D.strain (mask f θ) T := by
  refine le_trans (mul_le_mul_of_nonneg_right (mask_mass f θ) (separation_nonneg _)) ?_
  rw [← total_const,strain]
  refine total_mono (mask_nonneg _ _) fun x y h => distinguish
    (D.unit_state _ _) (D.unit_state _ _) (D.effect x) hd ?_
  have hk := hg x y (mask_ne.mp h).2.1
  rw [accept,accept,← ht x y (mask_ne.mp h).2.2] at hk
  exact hk

omit [Fintype I] in
lemma original_budget (f : BooleanFunction n) (θ : BitString n → I) (x : BitString n)
    (i : Fin n) : addressIncidence (mask f θ x) x id i ≤ 1 :=
  projection_budget (e:=id) (fun j => .inr ⟨j,fun _ => rfl⟩) f θ x i

/-- Arbitrary advice and coherent queries to arbitrary signals. Even the
formula used at each address may depend on all the public controls. -/
theorem signal_advice (hq : D.Offers θ l T) (hd : 0 ≤ δ) (hg : D.Separates T f δ)
    (ht : ∀ x y, θ x = θ y → D.test x = D.test y)
    (hu : ∀ t < T, ∀ x y, θ x = θ y → D.layer t x = D.layer t y) :
    (drift f - drift θ) * separation δ ≤
      D.strain (mask f θ) 0 / 2^n + 4 * ∑ t ∈ range T, D.price θ l t := by
  have h := (measured hd hg ht).trans (weighted_signals (mask_nonneg f θ)
    (mask_symm _ _) (original_budget _ _) (fun _ _ h => (mask_ne.mp h).2.2) hq
      (fun t h x y he => hu t h x y (mask_ne.mp he).2.2))
  unfold price
  rw [← sum_div]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  rw [mul_right_comm]
  exact h.trans_eq (by field_simp; ring)

theorem signal_gap (hq : D.Offers θ l T) (hp : D.Public θ T)
    (hd : 0 ≤ δ) (hg : D.Separates T f δ) :
    (drift f - drift θ) * separation δ ≤ 4 * ∑ t ∈ range T, D.price θ l t := by
  have h := signal_advice hq hd hg hp.test hp.layer
  rwa [D.common (W:=mask f θ) (fun _ _ h => hp.start _ _ (mask_ne.mp h).2.2),
    zero_div,zero_add] at h

theorem bounded (hq : D.Offers θ l T) (hp : D.Public θ T)
    (hg : D.Separates T f (1/3)) :
    drift f - 36 * (∑ t ∈ range T, D.price θ l t) ≤ drift θ := by
  have h := signal_gap hq hp (by norm_num) hg
  have hs : 0 ≤ ∑ t ∈ range T, D.price θ l t := by
    unfold price bill
    positivity
  apply le_of_mul_le_mul_right _ (by linarith only [separation_third] : 0 < separation (1/3))
  linarith only [h,mul_le_mul_of_nonneg_right separation_third hs]

end Process

end QGCT.Quantum.SatNeighbor
