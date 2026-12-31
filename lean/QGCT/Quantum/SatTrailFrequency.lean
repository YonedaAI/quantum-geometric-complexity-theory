module

public import QGCT.Quantum.SatTrailAmplification

/-!
# How often each actual reused gate is requested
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

def freq (C : Circuit signature L 1) (F : BitString n → Finset (Pins C)) (w : Pins C) :=
  (∑ x, if w ∈ F x then (1:ℝ) else 0) / energy (ones n) univ

lemma freq_nonneg : 0 ≤ freq C F w :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (unit_pos _).le

lemma freq_le : freq C F w ≤ 1 := by
  rw [freq,div_le_iff₀ (unit_pos _),one_mul,energy]
  exact sum_le_sum fun _ _ => by split <;> simp [ones]

lemma Schedule.skips (hf : Schedule C e R t univ F) (hp : Projection e)
    (hw : least C e w univ ≤ t) : freq C F w = 0 := by
  have hm (x) : w ∉ F x := by
    intro h
    have ht := ((hf _ (mem_univ x) _).mp h).2
    exact ht.not_ge ((least_mono hp w (subset_univ _)).trans hw)
  simp [freq,hm]

lemma Schedule.depth_eq (hf : Schedule C e (signals C) t univ F) :
    depth C F = ∑ w ∈ signals C, freq C F w := by
  have he (x) : ((F x).card:ℝ) =
      ∑ w ∈ signals C, if w ∈ F x then (1:ℝ) else 0 := by
    rw [← sum_filter]
    have hh : F x ⊆ signals C := fun w hw => ((hf _ (mem_univ _) _).mp hw).1
    rw [filter_mem_eq_inter,inter_eq_right.mpr hh]
    simp
  unfold depth lengthSum freq
  simp only [show ∀ x, ones n x = 1 from fun _ => rfl,one_pow,one_mul,he,← sum_div]
  rw [sum_comm]


end QGCT.Quantum.SatTrail
