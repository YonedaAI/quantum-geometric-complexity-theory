module

public import QGCT.Quantum.SatAdaptiveCode

/-!
# Potential decrease for one recovered observation
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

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

open SatConditional Cslib.Quantum

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ : BitString n → Matrix H H ℂ} {decoder : Pins C → BitString n → POVM Bool H}
    {lo hi : ℝ}

lemma debt_true (p : BitString n → ℝ) {F : POVM Bool H}
    (hf : ∀ x ∈ A, decoder w x = F) (ht : ∀ x ∈ A, observe C e w x = true) :
    energy p A * (hi - F.densityProb (blend ρ p A) true) ≤ debt C e ρ decoder lo hi p w A := by
  rw [mul_sub,blend_prob,energy,sum_mul,← sum_sub_distrib,debt]
  refine sum_le_sum fun x hx => ?_
  simp only [deficit,ht _ hx,hf _ hx,ite_true,← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)

lemma debt_false (p : BitString n → ℝ) {F : POVM Bool H}
    (hf : ∀ x ∈ A, decoder w x = F) (ht : ∀ x ∈ A, observe C e w x = false) :
    energy p A * (F.densityProb (blend ρ p A) true - lo) ≤ debt C e ρ decoder lo hi p w A := by
  rw [mul_sub,blend_prob,energy,sum_mul,← sum_sub_distrib,debt]
  refine sum_le_sum fun x hx => ?_
  simp only [deficit,ht _ hx,hf _ hx,Bool.false_eq_true,ite_false,← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)

def potential (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (decoder : Pins C → BitString n → POVM Bool H)
    (lo hi : ℝ) (p : BitString n → ℝ) (P : Finset (Pins C)) (A : Finset (BitString n)) :=
  2 * Real.log 2 * chi ρ p A + 8 * (hi-lo) * total C e ρ decoder lo hi p P A

lemma potential_nonneg (hρ : ∀ x, IsDensityMatrix (ρ x)) (hg : lo ≤ hi) :
    0 ≤ potential C e ρ decoder lo hi p P A :=
  add_nonneg (mul_nonneg (by positivity) (chi_nonneg hρ _ _))
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hg)) total_nonneg)

lemma potential_zero (he : energy p A = 0) : potential C e ρ decoder lo hi p P A = 0 := by
  have ht : total C e ρ decoder lo hi p P A = 0 :=
    sum_eq_zero fun w _ => sum_eq_zero fun x hx => by rw [zero_at he hx,zero_mul]
  simp [potential,chi_zero _ he,ht]

theorem split (hρ : ∀ x, IsDensityMatrix (ρ x)) (hg : lo ≤ hi) (p : BitString n → ℝ)
    (hw : w ∈ P) (hd : Disjoint B U)
    (hf : ∃ F, ∀ x ∈ B ∪ U, decoder w x = F)
    (ht : ∀ x ∈ B, observe C e w x = true) (hs : ∀ x ∈ U, observe C e w x = false) :
    let J := potential C e ρ decoder lo hi p
    let Δ := J P (B ∪ U) - (J (P.erase w) B + J (P.erase w) U)
    0 ≤ Δ ∧
    4 * energy p B * energy p U * (hi-lo)^2 ≤ energy p (B ∪ U) * Δ := by
  obtain ⟨F,hf⟩ := hf
  intro J Δ
  have hz : Δ = 2 * Real.log 2 * (chi ρ p (B ∪ U) - (chi ρ p B + chi ρ p U)) +
      8 * (hi-lo) * (debt C e ρ decoder lo hi p w B + debt C e ρ decoder lo hi p w U) := by
    unfold Δ J potential
    rw [total_join hd,total_step hw,total_step (A:=U) hw]
    ring
  have ht' := debt_true (ρ:=ρ) (lo:=lo) (hi:=hi) p
    (fun x hx => hf x (mem_union_left _ hx)) ht
  have hs' := debt_false (ρ:=ρ) (lo:=lo) (hi:=hi) p
    (fun x hx => hf x (mem_union_right _ hx)) hs
  have hn := penalize (energy_nonneg p B) (energy_nonneg p U)
    debt_nonneg debt_nonneg hg ht' hs' (readout hρ p hd F)
  rw [← hz,← energy_join p hd] at hn
  refine ⟨?_,hn⟩
  rcases (energy_nonneg p (B ∪ U)).eq_or_lt with h|h
  · have hu := h.trans (energy_join p hd)
    have eb := energy_nonneg p B
    have eu := energy_nonneg p U
    unfold Δ J
    rw [potential_zero h.symm,potential_zero (A:=B) (p:=p) (by linarith only [eb,eu,hu]),
      potential_zero (A:=U) (p:=p) (by linarith only [eb,eu,hu])]
    norm_num
  exact nonneg_of_mul_nonneg_right (le_trans (by
    have hb := energy_nonneg p B
    have hu := energy_nonneg p U
    positivity) hn) h


end QGCT.Quantum.SatAdaptive
