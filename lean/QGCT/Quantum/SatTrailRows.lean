module

public import QGCT.Quantum.SatTrailFrequency

/-!
# A common geometric bound independent of the chosen projection
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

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

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

lemma full_input (i : Fin L) : inputCost (id : BitString L → BitString L) i = 1 := by
  unfold inputCost
  split
  · rename_i h
    obtain ⟨b,hb⟩ := h
    exact (Bool.false_ne_true ((hb (fun _ => false)).trans (hb (fun _ => true)).symm)).elim
  rfl

lemma width_le (C : Circuit signature L 1) (e : BitString n → BitString L) (w : Pins C) :
    width C e w ≤ width C (id : BitString L → BitString L) w := by
  induction w using C.program.wire_induction with
  | input i => rw [width,width,full_input]; exact input_small e _
  | gate g ih =>
    rw [width_gate,width_gate]
    refine sum_le_sum fun i _ => ?_
    unfold termWidth
    split
    · exact le_rfl
    exact ih _

lemma term_le (C : Circuit signature L 1) (e : BitString n → BitString L) (w : Pins C) :
    termWidth C e w ≤ termWidth C (id : BitString L → BitString L) w := by
  unfold termWidth
  split
  · exact le_rfl
  exact width_le _ _ _

lemma sensitivity_witness (C : Circuit signature L 1) (e : BitString n → BitString L) :
    ∃ W, Witness W (ones n) ∧ Separates C e W ∧
      drift (response C e) * energy (ones n) univ ≤ rectangle W univ univ := by
  let U := SatNeighbor.mask (response C e) (fun _ => ())
  have hw : Capacity U := ⟨mask_nonneg _ _,mask_symm _ _,
    projection_budget (e:=id) (fun i => Or.inr ⟨i,fun _ => rfl⟩) _ _⟩
  refine ⟨scaleBy U (ones n),scaled_witness hw _,?_,?_⟩
  · exact fun _ _ h => (mask_ne.mp (left_ne_zero_of_mul h)).2.1
  have hh : drift (response C e) * 2^n ≤ mass U := by
    simpa using mask_mass (response C e) (fun _ => ())
  rw [unit_mass]
  simpa only [rectangle,scaleBy,ones,one_mul,mul_one,mass] using hh


/-- Each coordinate is the uniform-input average of a single gate's
conditional standard deviation weight. Unrequested gates cost zero. -/
def exposure (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (w : Pins C) :=
  (∑ x, if w ∈ F x then scoreAt C e (ones n) univ (F x) x w else 0) / energy (ones n) univ

lemma exposure_nonneg : 0 ≤ exposure C e F w := by
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (unit_pos _).le
  split
  · exact uncertainty_nonneg
  exact le_rfl

lemma exposure_freq : exposure C e F w ≤ freq C F w := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ?_) (unit_pos _).le
  split
  · exact uncertainty_le
  exact le_rfl

lemma exposure_le : exposure C e F w ≤ 1 := exposure_freq.trans freq_le

lemma Schedule.ignores (hf : Schedule C e R t univ F) (hp : Projection e)
    (hw : least C e w univ ≤ t) : exposure C e F w = 0 :=
  le_antisymm (exposure_freq.trans_eq (hf.skips hp hw)) exposure_nonneg

lemma Schedule.tally_sum (hf : Schedule C e (signals C) t univ F) (f : Pins C → ℝ) :
    tally C e (ones n) univ F f / energy (ones n) univ =
      ∑ w ∈ signals C, f w * exposure C e F w := by
  have he (x) : (∑ w ∈ F x, f w * scoreAt C e (ones n) univ (F x) x w) =
      ∑ w ∈ signals C, if w ∈ F x then f w * scoreAt C e (ones n) univ (F x) x w else 0 := by
    rw [← sum_filter]
    have hh : F x ⊆ signals C := fun w hw => ((hf _ (mem_univ _) _).mp hw).1
    rw [filter_mem_eq_inter,inter_eq_right.mpr hh]
  unfold tally
  simp only [show ∀ x, ones n x = 1 from fun _ => rfl,one_pow,one_mul,he]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [exposure,← mul_div_assoc,mul_sum]
  simp [mul_ite]

lemma Schedule.uncertainty_eq (hf : Schedule C e (signals C) t univ F) :
    uncertaintySum C e F = ∑ w ∈ signals C, exposure C e F w := by
  simpa only [uncertaintySum,one_mul] using hf.tally_sum (fun _ => 1)

theorem Schedule.projected (hf : Schedule C e (signals C) t univ F)
    (hp : Projection e) (ht : 1 ≤ t) :
    drift (response C e) ≤ (Real.sqrt (termWidth C id (C.outputs 0)) +
      ∑ w ∈ signals C, Real.sqrt (width C id w) * exposure C e F w) * Real.sqrt t := by
  obtain ⟨W,hw,ho,hm⟩ := sensitivity_witness C e
  have hh : drift (response C e) ≤ amplitude C e (ones n) univ F /
      energy (ones n) univ * Real.sqrt t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (unit_pos _)]
    exact hm.trans (hf.amplify hp ht hw ho)
  rw [amplitude,add_div,mul_div_cancel_right₀ _ (unit_pos _).ne',hf.tally_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (add_le_add (Real.sqrt_le_sqrt (Nat.cast_le.mpr (term_le C e _)))
      (sum_le_sum fun w _ => mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (width_le C e w))) exposure_nonneg)) (Real.sqrt_nonneg _))


end QGCT.Quantum.SatTrail
