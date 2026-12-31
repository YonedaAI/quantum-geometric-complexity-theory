module

public import QGCT.Quantum.SatBandPower

/-!
# Charging only unresolved requests outside an arbitrary erasure set
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBand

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
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional SatTrail SatContrast

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

variable {Z N : ℝ}

variable {m : Pins C → BitString n → Bool}

/-- Only requests that are neither covered by the chosen mask nor
lost in the erased set contribute to this conditional cost. -/
def unseen (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (Z N : ℝ)
    (m : Pins C → BitString n → Bool) (P : Finset (Pins C)) :=
  mean C F (fun w x => if m w x = true ∨ w ∈ P then 0 else weight C e F Z N w x)

lemma unseen_le (hf : Schedule C e (signals C) t univ F) (hN : 0 ≤ N) (hp : Projection e)
    (m : Pins C → BitString n → Bool) (P : Finset (Pins C)) :
    unseen C e F Z N m P ≤ volume C e N P := by
  let f := fun w => if w ∈ P then 0 else (min N (least C e w univ:ℝ):ℝ)
  have h : unseen C e F Z N m P ≤ tally C e (ones n) univ F f / energy (ones n) univ := by
    refine mean_mono fun x w _ => ?_
    change (if _ then _ else _) ≤ f w * score C e F w x
    split
    · exact mul_nonneg (by unfold f;split <;> first | exact le_rfl | exact le_min hN (Nat.cast_nonneg _)) score_nonneg
    rename_i h
    rw [show f w = min N (least C e w univ:ℝ) from ite_eq_right (fun hu => h (Or.inr hu))]
    exact weight_le C F hp hN Z w x
  rw [hf.tally_sum] at h
  have hh := h.trans (sum_le_sum fun w _ => mul_le_of_le_one_right
    (show 0 ≤ f w by unfold f;split <;> first | exact le_rfl | exact le_min hN (Nat.cast_nonneg _)) exposure_le)
  simpa only [f,sum_filter,ite_not,volume,sdiff_eq_filter] using hh

lemma erased (hf : Schedule C e (signals C) t univ F) (hN : 0 ≤ N)
    (m : Pins C → BitString n → Bool) (P : Finset (Pins C)) :
    omitted C F m (weight C e F Z N) ≤ P.card * N + unseen C e F Z N m P := by
  let f := fun w : Pins C => if w ∈ P then N else 0
  have h : omitted C F m (weight C e F Z N) ≤
      tally C e (ones n) univ F f / energy (ones n) univ + unseen C e F Z N m P := by
    change _ ≤ mean C F (fun w x => f w * score C e F w x) + _
    rw [unseen,mean_add]
    refine mean_mono fun x w _ => ?_
    have hf : 0 ≤ f w * score C e F w x :=
      mul_nonneg (by unfold f;split <;> positivity) score_nonneg
    by_cases hw : w ∈ P
    · cases h : m w x with
      | true => simpa [h] using hf
      | false =>
        simp only [Bool.false_eq_true,ite_false,hw,or_true,ite_true,f,add_zero]
        exact ((bill_le Z hN _ score_nonneg).trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left
          (pow_le_of_le_one score_nonneg score_le (by norm_num)) (by positivity))
    cases h : m w x with
    | true => simpa [h] using hf
    | false => simp [f,hw]
  rw [hf.tally_sum] at h
  refine h.trans (add_le_add_left (le_trans (sum_le_sum fun w _ => mul_le_of_le_one_right
    (show 0 ≤ f w by unfold f;split <;> positivity) exposure_le) ?_) _)
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun _ hh => (mem_filter.mp hh).2))) (by positivity)


end QGCT.Quantum.SatBand
