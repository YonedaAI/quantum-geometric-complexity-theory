module

public import QGCT.Quantum.SatConditionalFibers

/-!
# An unrestricted conditional-information inequality for signed witnesses
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable [Fintype I]
def keep (W : BitString n → BitString n → ℝ) (ρ : BitString n → K)
    (x y : BitString n) := if ρ x = ρ y then W x y else 0

omit [Fintype I] in
lemma keep_capacity (hw : Capacity W) (ρ : BitString n → K) : Capacity (keep W ρ) := by
  refine ⟨fun x y => ?_,fun x y => ?_,fun x i => ?_⟩
  · unfold keep
    split
    · exact hw.positive x y
    exact le_rfl
  · simp only [keep,eq_comm (a:=ρ x),hw.symmetric x y]
  refine le_trans (sum_le_sum fun y _ => ?_) (hw.limit x i)
  by_cases h : ρ x = ρ y <;> simp [keep,h]
  split
  · exact le_rfl
  exact hw.positive x y

omit [Fintype I] in
lemma keep_residual (hw : Residual W θ h) (ρ : BitString n → K) :
    Residual (keep W ρ) (fun x => (θ x,ρ x)) h := by
  have he (x y) (hx : keep W ρ x y ≠ 0) : W x y ≠ 0 ∧ ρ x = ρ y := by
    by_cases ht : ρ x = ρ y
    · exact ⟨by simpa [keep,ht] using hx,ht⟩
    simp [keep,ht] at hx
  exact ⟨keep_capacity hw.toCapacity ρ,fun x y hx =>
    Prod.ext (hw.same _ _ (he x y hx).1) (he x y hx).2,
    fun x y hx => hw.opposite _ _ (he x y hx).1⟩

lemma crossing_fibers (ρ : BitString n → K) (he : ∀ x y, W x y ≠ 0 → θ x = θ y) :
    (∑ i, changed W ρ (block θ i)) = changed W ρ univ := by
  unfold changed rectangle
  rw [← sum_fiberwise univ θ]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
  refine sum_subset (subset_univ _) fun y _ hy => ?_
  have h : W x y = 0 := by
    by_contra h
    exact hy (mem_block.mpr ((he _ _ h).symm.trans (mem_filter.mp hx).2))
  simp [h]

lemma decompose (p : BitString n → ℝ) (ρ : BitString n → K)
    (he : ∀ x y, W x y ≠ 0 → θ x = θ y) :
    quotient W p = crossingMass (scaleBy W p) p ρ θ + quotient (keep W ρ) p := by
  rw [quotient,quotient,crossingMass,← add_div,
    crossing_fibers (W:=scaleBy W p) (θ:=θ) ρ (fun x y h => he x y (left_ne_zero_of_mul h))]
  refine congrArg (· / energy p univ) ?_
  rw [changed,rectangle,mass,mass,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by by_cases h : ρ x = ρ y <;> simp [h,keep,scaleBy]

theorem forecast_output (hw : Witness (scaleBy W p) p)
    (hs : ∀ x y, W x y ≠ 0 → θ x = θ y)
    (hf : ∀ x y, W x y ≠ 0 → response C e x ≠ response C e y)
    {f : Pins C → BitString n → ℝ} (hc : Causal C e R θ f)
    (hp : Projection e) (ho : C.outputs 0 ∈ R) (hsr : P ⊆ R) (hz : Determines C e R P θ) :
    quotient W p ^ 2 ≤ expected C e R P θ p * min (fresh p (record C e R) θ) (risk C e P f p) := by
  have hzero : keep W (record C e R) = fun _ _ => 0 := by
    funext x y
    unfold keep
    split
    · rename_i h
      exact by_contra fun hn => hf x y hn (congrFun h ⟨_,ho⟩)
    rfl
  rw [decompose p (record C e R) hs,hzero]
  simpa [quotient,mass,scaleBy] using hw.forecast hp hc hsr hz

theorem adaptive_output (hw : Witness (scaleBy W p) p)
    (hs : ∀ x y, W x y ≠ 0 → θ x = θ y)
    (hf : ∀ x y, W x y ≠ 0 → response C e x ≠ response C e y)
    (hp : Projection e) (ho : C.outputs 0 ∈ R) (hsr : P ⊆ R) (hz : Determines C e R P θ) :
    quotient W p ^ 2 ≤ expected C e R P θ p * fresh p (record C e R) θ := by
  have ha := forecast_output (f:=fun _ _ => 0) hw hs hf (fun _ _ _ _ _ => rfl) hp ho hsr hz
  exact ha.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) expected_nonneg)

theorem signed_output (hw : Witness (scaleBy W p) p)
    (hs : ∀ x y, W x y ≠ 0 → θ x = θ y)
    (hf : ∀ x y, W x y ≠ 0 → response C e x ≠ response C e y)
    (hp : Projection e) :
    quotient W p ^ 2 ≤ reads C e * fresh p (record C e (roots C)) θ := by
  have ha := adaptive_output hw hs hf hp (R:=roots C) (mem_insert_self _ _) Subset.rfl
    (fun _ h he => (he h).elim)
  exact ha.trans (mul_le_mul_of_nonneg_right
    ((expected_le hp _ _ _ _).trans (Nat.cast_le.mpr (roots_cost _ _))) (fresh_nonneg _ _ _))

theorem shared_output (hw : Residual W θ (response C e)) (hp : Projection e)
    (p : BitString n → ℝ) :
    quotient W p ^ 2 ≤ reads C e * fresh p (record C e (roots C)) θ :=
  signed_output (scaled_witness hw.toCapacity p) hw.same hw.opposite hp

end QGCT.Quantum.SatConditional
