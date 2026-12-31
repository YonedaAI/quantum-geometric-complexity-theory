module

public import QGCT.Masking.QueryPin

/-!
# Alternating sums of quantum amplitudes

A query contributes one address to amplitude degree, even when the
output probability can see twice as many. Projecting the final state
against a fixed accepting state retains the degree bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n t : ℕ} {p : BooleanFunction n → ℂ} {S : Finset (BitString n)}

theorem Expansion.alternating (h : Expansion t p) (hs : t < #S) (g : BooleanFunction n) :
    ∑ T ∈ S.powerset, (-1:ℂ)^T.card * p (flipSet g T) = 0 := by
  induction h with
  | add _ _ ih ih' => simp only [mul_add,sum_add_distrib,ih,ih',add_zero]
  | supported p D hd hp =>
    obtain ⟨a,ha,hD⟩ := not_subset.mp (show ¬ S ⊆ D from fun h =>
      (not_le.mpr hs) ((card_le_card h).trans hd))
    rw [← insert_erase ha,sum_powerset_insert (notMem_erase a S),← sum_add_distrib]
    apply sum_eq_zero
    intro T hT
    have ht : a ∉ T := notMem_mono (mem_powerset.mp hT) (notMem_erase a S)
    have he : p (flipSet g (insert a T)) = p (flipSet g T) := by
      apply hp
      intro x hx
      have hn : x ≠ a := fun h => hD (h ▸ hx)
      simp [flipSet,hn]
    rw [he,card_insert_of_notMem ht,pow_succ]
    ring

theorem Expansion.anchor (h : Expansion t p) (hs : t < #S) (g : BooleanFunction n) :
    (p g).re ≤ ∑ T ∈ S.powerset.erase ∅, |(p (flipSet g T)).re| := by
  have hh := h.alternating hs g
  rw [← add_sum_erase _ _ (show ∅ ∈ S.powerset by simp),card_empty,pow_zero,one_mul,
    flipSet_empty] at hh
  have he := congrArg Complex.re (eq_neg_of_add_eq_zero_left hh)
  rw [Complex.neg_re,Complex.re_sum,← sum_neg_distrib] at he
  rw [he]
  apply sum_le_sum
  intro T _
  rw [show (-1:ℂ)^T.card = ((-1:ℝ)^T.card:ℝ) by push_cast; rfl,Complex.re_ofReal_mul]
  apply (le_abs_self _).trans
  simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem effect_pair {A : Module.End ℂ H} (hs : A.IsSymmetric) (hA : IsEffect A) (v w : H) :
    |(inner ℂ v (A w)).re| ≤ Real.sqrt (prob A v) * Real.sqrt (prob A w) := by
  have hc : (inner ℂ w (A v)).re = (inner ℂ v (A w)).re := by
    rw [← hs v w,← inner_conj_symm,Complex.conj_re]
  have h (z : ℝ) : 0 ≤ prob A w * (z*z) + (-2 * (inner ℂ v (A w)).re)*z + prob A v := by
    have h' := (hA (v - (z:ℂ) • w)).1
    simp only [prob,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,hc] at h' ⊢
    linarith only [h']
  have hd := discrim_le_zero h
  unfold discrim at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (hA v).1,Real.sq_sqrt (hA w).1]
  linarith only [hd]

namespace Experiment

variable (E : Experiment n t)

def output (f : BooleanFunction n) := queryRun E.x E.U (bitOracle E.Z f) t

def pairing (g f : BooleanFunction n) := inner ℂ (E.output g) (E.A (E.output f))

theorem expansion_pairing (g : BooleanFunction n) : Expansion t (E.pairing g) := by
  unfold pairing
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  apply Expansion.sum _ (fun i f => E.A (E.output f) i * star (E.output g i))
  exact fun i => (expansion_linear (p := E.output) (expansion_state E.x E.U t) E.A i).mul
    (Expansion.const 0 _)

theorem anchor (hs : t < #S) (g : BooleanFunction n) :
    Real.sqrt (E.accept g) ≤ ∑ T ∈ S.powerset.erase ∅, Real.sqrt (E.accept (flipSet g T)) := by
  by_cases hn : 0 < E.accept g
  · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hn)
    rw [Real.mul_self_sqrt hn.le,mul_sum]
    apply ((E.expansion_pairing g).anchor hs g).trans
    exact sum_le_sum fun _ _ => effect_pair E.symm E.effect _ _
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hn)]
    positivity

end Experiment
end Coherent

end QGCT.Masking
