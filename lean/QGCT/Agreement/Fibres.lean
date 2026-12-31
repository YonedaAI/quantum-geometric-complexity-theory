module

public import QGCT.Agreement.Scale

/-!
# Shrinking the translation sum to the parity coordinates actually read
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

open Interpolation

variable (R : Fin d → BitString n) (g : BooleanFunction d) (f : BooleanFunction n)
    (z : Fin m → BitString n) {j : ℕ}

theorem same_cell {a b : BitString n} (h : project R a = project R b) (x : BitString n) :
    project R (shift (shift a b) x) = project R x := by
  funext i
  have hi : Amplifier.character (R i) a = Amplifier.character (R i) b := congrFun h i
  simp [Interpolation.project,Amplifier.character_add,hi]

theorem same_payoff {a b : BitString n} (h : project R a = project R b) :
    correlation f z (g ∘ project R) (shift a b) = payoff z f (g ∘ project R) := by
  simp only [correlation,payoff,Function.comp_apply,same_cell R h]

theorem fibre_lower (j : ℕ) (y : BitString d) :
    (∑ _ ∈ part (project R) y, payoff z f (g ∘ project R) ^ (2*j)) ≤
      response j f z (g ∘ project R) := by
  rcases (part (project R) y).eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,sum_empty]
    exact response_nonneg _ _ _
  let v (b : BitString n) := correlation f z (g ∘ project R) b ^ (2*j)
  have he : ∑ b ∈ part (project R) y, payoff z f (g ∘ project R) ^ (2*j) =
      ∑ b ∈ part (project R) y, v (translate a b) := by
    refine sum_congr rfl fun b hb => ?_
    have hh := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    simp only [v,translate_apply,same_payoff R g f z hh]
  rw [he]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => (even_two_mul j).pow_nonneg _)).trans_eq (Equiv.sum_comp (translate a) v)

theorem invariant_lower (j : ℕ) :
    (2:ℝ)^n * payoff z f (g ∘ project R) ^ (2*j) ≤
      2^d * response j f z (g ∘ project R) := by
  have hh := sum_le_sum (s := univ) (fun y _ => fibre_lower R g f z j y)
  have he := sum_fiberwise univ (project R) (fun _ => payoff z f (g ∘ project R) ^ (2*j))
  unfold part at hh
  rw [he,sum_const,sum_const] at hh
  simpa only [card_univ,nsmul_eq_mul,rows,Nat.cast_pow,Nat.cast_ofNat] using hh

theorem invariant_margin {B : ℝ}
    (hL : (2:ℝ)^d * B^(2*j) ≤ 2^(n+1))
    (h : 2 * response j f z (g ∘ project R) < (m:ℝ)^(2*j)) :
    B * payoff z f (g ∘ project R) < m := by
  let t := payoff z f (g ∘ project R)
  have hb : (2:ℝ)^d * (B*t)^(2*j) < 2^d * (m:ℝ)^(2*j) := by
    rw [mul_pow,← mul_assoc]
    have hs := (mul_le_mul_of_nonneg_right hL ((even_two_mul j).pow_nonneg t))
    apply hs.trans_lt
    rw [pow_succ]
    have hi : (2:ℝ)^n * t^(2*j) ≤ 2^d * response j f z (g ∘ project R) :=
      invariant_lower R g f z j
    linarith only [hi,mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < 2^d)]
  by_contra! hv
  exact hb.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv _) (by positivity))
end QGCT.Agreement
