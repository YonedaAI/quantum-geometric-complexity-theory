module

public import QGCT.Masking.QueryFingerprintTest
public import QGCT.Masking.QueryDifference

/-!
# Pointwise one-sided quantum certificates and Walsh polynomials

A candidate needs positive probability at one designated table, and
exact zero on every member of the forbidden class. The polynomial
degree is exactly the query budget. The constructive direction uses
one simultaneous character experiment and one rank-one effect.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open scoped ComplexConjugate Classical

namespace Coherent.Witness

open Fingerprint

variable {n t : ℕ} {x : BooleanFunction n} {F : Finset (BooleanFunction n)}
    {p : BooleanFunction n → ℂ}

def Possible (F : Finset (BooleanFunction n)) (x : BooleanFunction n) (t : ℕ) : Prop :=
  ∃ E : Experiment n t, 0 < E.accept x ∧ ∀ f ∈ F, E.accept f = 0

def Separates (F : Finset (BooleanFunction n)) (x : BooleanFunction n)
    (p : BooleanFunction n → ℂ) : Prop := p x ≠ 0 ∧ ∀ f ∈ F, p f = 0

theorem expansion_real (hp : Expansion t p) :
    Expansion t (fun f => ((p f).re:ℂ)) := by
  have hh := (hp.add hp.conj).mul (Expansion.const 0 ((2:ℂ)⁻¹))
  convert hh using 1
  funext f
  rw [← starRingEnd_apply,Complex.add_conj]
  push_cast
  ring

theorem Possible.polynomial (h : Possible F x t) :
    ∃ p, Expansion t p ∧ Separates F x p := by
  obtain ⟨E,hx,hh⟩ := h
  refine ⟨_,expansion_real (E.expansion_pairing x),?_,fun f hf => ?_⟩
  · change (E.accept x:ℂ) ≠ 0
    exact_mod_cast hx.ne'
  have hu := effect_pair E.symm E.effect (E.output x) (E.output f)
  change |(E.pairing x f).re| ≤ Real.sqrt (E.accept x) * Real.sqrt (E.accept f) at hu
  rw [hh f hf,Real.sqrt_zero,mul_zero,abs_nonpos_iff] at hu
  simp [hu]

def coefficients (t : ℕ) (p : BooleanFunction n → ℂ) : Space n (Bool × (masks n t)) :=
  pack fun j => conj (Fourier p j) • rest n

theorem overlap (hp : Expansion t p) (f : BooleanFunction n) :
    inner ℂ (coefficients t p) (state (J := masks n t) Subtype.val f) =
      (normal (masks n t):ℂ) * ((2:ℂ)^Fintype.card (BitString n) * p f) := by
  rw [← hp.invert f,← sum_coe_sort (masks n t),coefficients,state,pack_inner,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_smul_left,inner_smul_right,inner_smul_right,starRingEnd_apply,
    starRingEnd_apply,star_star,inner_self_eq_norm_sq_to_K,rest_norm]
  push_cast
  unfold character
  ring

theorem polynomial_possible (hp : Expansion t p) (hx : Separates F x p) :
    Possible F x t := by
  let J := masks n t
  have hi : Nonempty (masks n t) := ⟨∅,by simp [masks]⟩
  have hh := reaches (J := masks n t) Subtype.val (t := t) (fun j => (mem_filter.mp j.property).2)
  let y := coefficients t p
  have hv : inner ℂ y (state (J := J) Subtype.val x) ≠ 0 := by
    rw [show y = coefficients t p from rfl,overlap hp]
    have hn : normal (masks n t) ≠ 0 := by unfold normal; positivity
    exact mul_ne_zero (by exact_mod_cast hn) (mul_ne_zero (by norm_num) hx.1)
  have hy : y ≠ 0 := fun h => hv (by rw [h,inner_zero_left])
  have ho : 0 < ‖y‖ ^ 2 := by positivity
  obtain ⟨E,hE⟩ := hh.test (scaledRankOne_symmetric y (‖y‖ ^ 2))
    (scaledRankOne_isEffect _ _ ho le_rfl)
  refine ⟨E,?_,fun f hf => ?_⟩
  · rw [hE,prob_scaledRankOne]
    exact div_pos (pow_pos (norm_pos_iff.mpr hv) 2) ho
  rw [hE,prob_scaledRankOne,show y = coefficients t p from rfl,overlap hp,hx.2 f hf]
  simp

theorem possible_iff :
    Possible F x t ↔ ∃ p, Expansion t p ∧ Separates F x p :=
  ⟨Possible.polynomial,fun ⟨_,hp,hx⟩ => polynomial_possible hp hx⟩

end Coherent.Witness

end QGCT.Masking
