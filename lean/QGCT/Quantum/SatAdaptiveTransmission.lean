module

public import QGCT.Quantum.SatAdaptiveInformation

/-!
# A conditional information charge for an entangled message
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

open Cslib Cslib.Quantum Matrix
open QGCT.Quantum.SatNeighbor QGCT.Quantum.SatConditional
open scoped Classical BigOperators

variable {n s : ℕ} {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {p : BitString n → ℝ} {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {A : Finset (BitString n)}

def privateState (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ) (x : BitString n) :=
  partialTraceLeft (ρ x)

omit [DecidableEq D] [Fintype Y] [DecidableEq Y] in
lemma left_real (τ : Matrix (D × Y) (D × Y) ℂ) (c : ℝ) :
    partialTraceLeft (c • τ) = c • partialTraceLeft τ := by
  ext i j
  simp only [partialTraceLeft_apply,Matrix.smul_apply,Finset.smul_sum]

omit [DecidableEq D] [Fintype Y] [DecidableEq Y] in
lemma private_blend (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) :
    partialTraceLeft (blend ρ p A) = blend (privateState ρ) p A := by
  unfold blend
  split
  · rfl
  simp only [pool,left_real,partialTraceLeft_sum,privateState]

lemma code_size {η : Matrix D D ℂ} (h : IsDensityMatrix η)
    (hs : Fintype.card D ≤ 2^s) : vonNeumannEntropy η ≤ s := by
  have hn := nonempty_of_isDensityMatrix h
  have hu : (Fintype.card D:ℝ) ≤ 2^s := by exact_mod_cast hs
  refine (vonNeumannEntropy_le_logb_card h).trans ?_
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
  exact (Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α:=D))) hu).trans_eq (Real.log_pow _ _)

lemma energy_private (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (p : BitString n → ℝ) (A : Finset (BitString n)) :
    (∑ x ∈ A, p x ^ 2 * vonNeumannEntropy (privateState ρ x)) ≤
      (∑ x ∈ A, p x ^ 2 * vonNeumannEntropy (ρ x)) + s * energy p A := by
  rw [energy,mul_comm (s:ℝ),sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (sub_le_iff_le_add.mp (vonNeumannEntropy_arakiLieb (hρ x))).trans
    (add_le_add_right (code_size (hρ x).partialTraceRight hs) _)

/-- Charging information in the receiver's prior state separately
permits arbitrary side information, even a mixed quantum register. -/
theorem transmitted (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (p : BitString n → ℝ) (A : Finset (BitString n)) :
    chi ρ p A ≤ chi (privateState ρ) p A + 2*s*energy p A := by
  have hd := blend_density hρ p A
  have ht := vonNeumannEntropy_subadditivity hd
  rw [private_blend] at ht
  have hu := ht.trans (add_le_add_left (code_size hd.partialTraceRight hs) _)
  rw [chi,chi]
  linarith only [mul_le_mul_of_nonneg_left hu (energy_nonneg p A),energy_private hρ hs p A]

variable {H : Type} [Fintype H] [DecidableEq H]

lemma known {τ : BitString n → Matrix H H ℂ} {v : Matrix H H ℂ}
    (hf : ∀ x ∈ A, τ x = v) (p : BitString n → ℝ) : chi τ p A = 0 := by
  by_cases he : energy p A = 0
  · exact chi_zero τ he
  have hb : pool τ p A = energy p A • v := by
    rw [pool,energy,sum_smul]
    exact sum_congr rfl fun x hx => by rw [hf x hx]
  rw [chi,blend,ite_eq_right he,hb,inv_smul_smul₀ he,energy,sum_mul]
  exact sub_eq_zero.mpr (sum_congr rfl fun x hx => by rw [hf x hx])


end QGCT.Quantum.SatAdaptive
