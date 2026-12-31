module

public import QGCT.Masking.QueryDenseFrame

/-!
# Reachable vectors for powers of pairwise correlations

Use a branch for every ordered tuple of input addresses. Even
repetitions cancel before the corresponding phase is implemented.
The inner product of the resulting states is a fixed power of the
normalized sign correlation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open scoped Classical

namespace Coherent.Dense

open Fingerprint

variable {n t k : ℕ}

abbrev Tuples (n t : ℕ) := Fin t → BitString n

def mask (z : Tuples n t) := (Recovery.cancel_pairs z).choose

theorem mask_size (z : Tuples n t) : #(mask z) ≤ t := (Recovery.cancel_pairs z).choose_spec.1

theorem mask_char (f : BooleanFunction n) (z : Tuples n t) :
    character f (mask z) = ((∏ i, sign (f (z i)):ℝ):ℂ) := by
  rw [(Recovery.cancel_pairs z).choose_spec.2 _ (fun _ => Mixed.sign_sq _),
    Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  cases f i <;> simp [QGCT.Langlands.Arithmetic.phaseSign,sign]

def samples (t : ℕ) (f : BooleanFunction n) := state (mask (n := n) (t := t)) f

theorem prepared (ht : t ≤ k) :
    Reaches (bitOracle (Bool × Tuples n t)) k (samples t) :=
  reaches mask (fun z => (mask_size z).trans ht)

def raw (f g : BooleanFunction n) := ∑ x, sign (f x) * sign (g x)

def bias (f g : BooleanFunction n) := raw f g / (2^n)

theorem bias_edits (f g : BooleanFunction n) :
    bias f g = 1 - 2*(Noise.edits f g:ℝ)/2^n := by
  have he (x) : sign (f x)*sign (g x) = 1 - 2*(if f x ≠ g x then 1 else 0) := by
    cases f x <;> cases g x <;> norm_num [sign]
  rw [bias,raw,sum_congr rfl (fun x _ => he x),sum_sub_distrib,← mul_sum,sum_boole]
  simp [Noise.edits,BitString,sub_div]

theorem inner_sample (t : ℕ) (f g : BooleanFunction n) :
    inner ℂ (samples t f) (samples t g) = ((bias f g ^ t:ℝ):ℂ) := by
  let J := Tuples n t
  have he : ∑ z : J, ∏ i, sign (f (z i)) * sign (g (z i)) = raw f g ^ t := by
    simpa only [prod_const,card_univ,Fintype.card_fin,raw] using
      (Fintype.prod_sum (fun (_ : Fin t) (x : BitString n) => sign (f x)*sign (g x))).symm
  have hh : normal J ^ 2 * raw f g ^ t = bias f g ^ t := by
    have hc : (Fintype.card J:ℝ) = (2^n)^t := by simp [J,Tuples,BitString]
    rw [bias,div_pow,eq_div_iff (by positivity),mul_right_comm,← hc,mul_comm _ (Fintype.card J:ℝ),
      normal_sq,one_mul]
  rw [← hh,← he,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,samples,samples,state,state,pack_inner]
  apply sum_congr rfl
  intro z _
  simp only [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,rest_norm,
    Complex.conj_ofReal,mask_char,prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_pow]
  push_cast
  ring

theorem norm_sample (t : ℕ) (f g : BooleanFunction n) :
    ‖inner ℂ (samples t f) (samples t g)‖ = |bias f g|^t := by
  rw [inner_sample,Complex.norm_real,Real.norm_eq_abs,abs_pow]

theorem sample_unit (t : ℕ) (f : BooleanFunction n) : ‖samples t f‖ = 1 :=
  (prepared (le_refl t)).norm f

end Coherent.Dense

end QGCT.Masking
