module

public import QGCT.Quantum.SatNeighborControls

/-!
# Coherent access with free outputs of reused gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {b c d a z p m n L k : ℕ}

variable {I K : Type} {f : BitString n → K} {θ : BitString n → I}
    {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {e : BitString n → BitString L} {T : ℕ} {δ : ℝ}
variable {C : Circuit signature L 1} {κ : ℝ}

lemma drift_record (hp : Projection e) (R : Finset (Pins C)) :
    drift (record C e R) ^ 2 ≤
      (∑ w ∈ R, cost C e R w : ℕ) * entropy (record C e R) := by
  have h := (full_law hp R univ).1
  unfold Law at h
  rw [card_univ,SatTrace.words,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [drift,entropy,div_pow,div_le_iff₀ (by positivity : 0 < ((2:ℝ)^n)^2)]
  exact h.trans_eq (by field_simp)

lemma drift_roots (hp : Projection e) (C : Circuit signature L 1) :
    drift (record C e (roots C)) ^ 2 ≤ reads C e * entropy (record C e (roots C)) :=
  (drift_record hp _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast roots_cost C e) (entropy_nonneg _))

lemma factor (hκ : 4 ≤ κ * separation δ) (hk : 0 < κ) :
    0 < separation δ := by
  by_contra! h
  linarith only [hκ,mul_nonpos_of_nonneg_of_nonpos hk.le h]

lemma normalized (hp : Projection e) {B : I → BitAlgorithm L Z}
    (hd : 0 ≤ δ) (hg : Gap e θ B T f δ) (hκ : 4 ≤ κ * separation δ) (hk : 0 < κ) :
    drift f - κ * T ≤ drift θ := by
  have h := gap_lower hp hd hg
  apply le_of_mul_le_mul_right _ (factor hκ hk)
  linarith only [h,mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α:=ℝ) T)]

theorem sharing (hp : Projection e) {B : (↥(roots C) → Bool) → BitAlgorithm L Z}
    (hd : 0 ≤ δ) (hg : Gap e (record C e (roots C)) B T f δ)
    (hκ : 4 ≤ κ * separation δ) (hk : 0 < κ) :
    (max 0 (drift f - κ * T)) ^ 2 ≤ reads C e * entropy (record C e (roots C)) := by
  have ht := normalized hp hd hg hκ hk
  exact (pow_le_pow_left₀ (le_max_left _ _)
    (max_le (by unfold drift; positivity) ht) 2).trans (drift_roots hp C)

def Decides (e : BitString n → BitString L) (θ : BitString n → I)
    (B : I → BitAlgorithm L Z) (T : ℕ) (g : BooleanFunction L) (ε : ℝ) :=
  ∀ x, if g (e x) then 1 - ε ≤ (B (θ x)).accept T (e x) else (B (θ x)).accept T (e x) ≤ ε

lemma Decides.gap {B : I → BitAlgorithm L Z} {g : BooleanFunction L} {ε : ℝ}
    (h : Decides e θ B T g ε) :
    Gap e θ B T (fun x => g (e x)) (1 - 2*ε) := by
  intro x y he
  have hx := h x
  have hy := h y
  cases h₁ : g (e x) <;> cases h₂ : g (e y) <;> simp [h₁,h₂] at he hx hy
  · exact le_trans (by linarith only [hx,hy]) (neg_le_abs _)
  · exact le_trans (by linarith only [hx,hy]) (le_abs_self _)

theorem preprocessing (hp : Projection e) {B : (↥(roots C) → Bool) → BitAlgorithm L Z}
    {g : BooleanFunction L} (h : Decides e (record C e (roots C)) B T g (1/3)) :
    (max 0 (drift (fun x => g (e x)) - 36 * T)) ^ 2 ≤
      reads C e * entropy (record C e (roots C)) := by
  refine sharing hp (by norm_num) h.gap ?_ (by norm_num)
  rw [show (1:ℝ) - 2*(1/3) = 1/3 by norm_num]
  linarith only [separation_third]

theorem exact_preprocessing (hp : Projection e) {B : (↥(roots C) → Bool) → BitAlgorithm L Z}
    {g : BooleanFunction L} (h : Decides e (record C e (roots C)) B T g 0) :
    (max 0 (drift (fun x => g (e x)) - 2 * T)) ^ 2 ≤
      reads C e * entropy (record C e (roots C)) := by
  refine sharing hp (by norm_num) h.gap ?_ (by norm_num)
  norm_num

end QGCT.Quantum.SatNeighbor
