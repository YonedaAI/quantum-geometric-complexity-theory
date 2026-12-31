module

public import QGCT.Quantum.SatTrailJoint

/-!
# Most thresholds work simultaneously for all high-sensitivity projections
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
    {F T₁ T₂ : Row C}

variable {series : ℕ → Row C}

variable {d : ℝ}

/-- A single threshold must force the lower bound even if the
projection and schedule are chosen after seeing that threshold. -/
def Good (C : Circuit signature L 1) (d : ℝ) (k i : ℕ) :=
  ∀ F : Row C, Test C d i F →
    d^2*k ≤ 12 * (2*C.size+1) * scale i * (1 + F.amount)

def goodSet (C : Circuit signature L 1) (d : ℝ) (k : ℕ) :=
  (range k).filter (Good C d k)

def badSet (C : Circuit signature L 1) (d : ℝ) (k : ℕ) :=
  (range k).filter fun i => ¬ Good C d k i

lemma Profile.choose (hf : Profile C d series) (k : ℕ) :
    ∃ T : ℕ → Row C, Profile C d T ∧
      ∀ i ∈ badSet C d k,
        12 * (2*C.size+1) * scale i * (1 + (T i).amount) ≤ d^2*k := by
  have hh (i : ℕ) : ∃ F : Row C, Test C d i F ∧
      (i ∈ badSet C d k → 12 * (2*C.size+1) * scale i * (1 + F.amount) ≤ d^2*k) := by
    by_cases hi : i ∈ badSet C d k
    · have hn := (mem_filter.mp hi).2
      unfold Good at hn
      push Not at hn
      obtain ⟨F,hF,hh⟩ := hn
      exact ⟨F,hF,fun _ => hh.le⟩
    exact ⟨series i,hf i,fun h => (hi h).elim⟩
  choose T hT hbad using hh
  exact ⟨T,hT,hbad⟩

lemma Profile.bad (hf : Profile C d series) (hd : 0 ≤ d) (k : ℕ) :
    4 * (badSet C d k).card ≤ k := by
  obtain ⟨T,ht,he⟩ := hf.choose k
  let z := 2*(C.size:ℝ)+1
  let f := fun i => 1 / ((scale i:ℝ) * (1 + (T i).amount))
  have hp (i) : 0 < (scale i:ℝ) * (1 + (T i).amount) :=
    mul_pos (Nat.cast_pos.mpr (scale_pos i)) (add_pos_of_pos_of_nonneg zero_lt_one (Row.amount_nonneg _))
  have hh (i) (hi : i ∈ badSet C d k) : 12*z ≤ (k:ℝ) * (d^2 * f i) := by
    unfold f
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (hp i)]
    unfold z
    linarith only [he i hi]
  have hs := (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun i _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (one_div_pos.mpr (hp i)).le))
  rw [sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_left (ht.harmonic hd k) (Nat.cast_nonneg _))
  unfold z at hu
  have hz : 0 < 2*(C.size:ℝ)+1 := by positivity
  have hn : 4*((badSet C d k).card:ℝ) ≤ k :=
    le_of_mul_le_mul_right (by linarith only [hu]) hz
  exact_mod_cast hn

theorem Profile.uniform (hf : Profile C d series) (hd : 0 ≤ d) (k : ℕ) :
    3*k ≤ 4*(goodSet C d k).card := by
  have hh : (goodSet C d k).card + (badSet C d k).card = k := by
    rw [goodSet,badSet,card_filter_add_card_filter_not,card_range]
  have hb := hf.bad hd k
  omega

theorem uniform (hp : Projection e) (hg : d ≤ drift (response C e)) (hd : 0 ≤ d) (k : ℕ) :
    3*k ≤ 4*(goodSet C d k).card := by
  obtain ⟨T,hT⟩ := scales_exist C e
  exact Profile.uniform (series:=fun i => row C e (T i)) (fun i => (hT i).test hp hg) hd k


end QGCT.Quantum.SatTrail
