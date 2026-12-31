module

public import QGCT.Quantum.SatAdviceGroup

/-!
# Bit budgets for possibly biased labels
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdvice

open Cslib Cslib.Quantum Matrix
open QGCT.Quantum.SatAdaptive QGCT.Quantum.SatFlow QGCT.Quantum.SatNeighbor QGCT.Quantum.SatConditional
open scoped Classical BigOperators

variable {n : ℕ} {H : Type} [Fintype H] [DecidableEq H]
    {p : BitString n → ℝ} {ρ : BitString n → Matrix H H ℂ}
    {A B U : Finset (BitString n)}

variable {I J : Type} [Fintype I] [Fintype J]
    {θ : BitString n → I} {σ : BitString n → J}

variable {b : ℕ}

lemma information_card (p : BitString n → ℝ) (σ : BitString n → J)
    (hb : Fintype.card J ≤ 2^b) (A : Finset (BitString n)) :
    information p σ A ≤ b * energy p A := by
  rcases (energy_nonneg p A).eq_or_lt with h|h
  · rw [information,sum_eq_zero (fun x hx => by rw [zero_at h.symm hx,zero_mul]),← h]
    simp
  obtain ⟨ν,hν⟩ := pieces_law σ h
  rw [local_entropy h hν,mul_comm (b:ℝ)]
  refine mul_le_mul_of_nonneg_left ((Cslib.Probability.PMF.entropy_le_log_card ν).trans ?_) h.le
  have hn : Nonempty J := ⟨σ 0⟩
  have hu : (Fintype.card J:ℝ) ≤ 2^b := by exact_mod_cast hb
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
  exact (Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α:=J))) hu).trans_eq
    (Real.log_pow _ _)

lemma fresh_card (p : BitString n → ℝ) (θ : BitString n → I) (σ : BitString n → J)
    (hb : Fintype.card J ≤ 2^b) : fresh p σ θ ≤ b := by
  rcases (energy_nonneg p univ).eq_or_lt with h|h
  · simp [fresh,← h]
  rw [fresh,div_le_iff₀ h]
  exact (sum_le_sum fun _ _ => information_card p σ hb _).trans_eq (by rw [← mul_sum,energies])


end QGCT.Quantum.SatAdvice
