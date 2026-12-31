module

public import QGCT.Masking.QueryPromiseAngle

/-!
# One uniform test against a class of small probabilities

The experiment has an exact zero on every translate of the reference.
The same test accepts every sufficiently small-probability competitor
with probability at least three quarters.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Real

namespace Coherent

variable {n t l : ℕ} {E : Experiment n t} {f : BooleanFunction n}

theorem Ready.coin_test (hE : Ready E) {w : Bool → ℝ} (hw : ∑ i, w i ^ 2 = 1) (l : ℕ) :
    ∃ A : Experiment n (l*(t+t)), ∀ u a,
      A.accept (translates u a) =
        (w true ^ 2 * cos (l*angle (E.accept u)) + w false ^ 2)^2 := by
  have hr (i : Bool) : turnIndex l i ≤ l := by cases i <;> simp [turnIndex]
  have hh := E.word.power_family hE.project E.unit hE.waits hw hr le_rfl
  obtain ⟨A,hA⟩ := hh.test (scaledRankOne_symmetric (mix w E.x) 1)
    (scaledRankOne_isEffect (mix w E.x) 1 zero_lt_one (by rw [mix_norm hw E.unit,one_pow]))
  refine ⟨A,fun u a => ?_⟩
  have ht : inner ℂ (mix w E.x)
      (superpose hE.project E.unitary E.x w (turnIndex l) (translates u a)) =
      ((w true ^ 2 * cos (l*angle (E.accept u)) + w false ^ 2 : ℝ):ℂ) := by
    rw [mix,superpose,pack_inner]
    simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      turns_inner E.unit (conjugate_involution _ _) (hE.phase u a),Fintype.sum_bool,
      turnIndex,ite_true,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_mul,cos_zero]
    push_cast
    ring
  rw [hA,prob_scaledRankOne,ht,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_one]

theorem Ready.promise (hE : Ready E) (hf : 0 < E.accept f) :
    ∃ q : ℕ, (q:ℝ)^2 * E.accept f ≤ 16*(t:ℝ)^2 ∧ ∃ A : Experiment n q,
      (∀ a, A.accept (translates f a) = 0) ∧
      ∀ g, 256 * E.accept g ≤ E.accept f → ∀ a, 3/4 ≤ A.accept (translates g a) := by
  have hb := (angle_bounds (E.range f).2).1
  obtain ⟨l,hl,hu⟩ := half_turn ((by positivity : 0 < 2 * √(E.accept f)).trans_le hb)
    (angle_le_pi _)
  obtain ⟨w,hw,hc⟩ := one_coin (cos_nonpos_of_pi_div_two_le_of_le hl
    (hu.trans (by linarith [pi_pos])))
  obtain ⟨A,hA⟩ := hE.coin_test hw l
  refine ⟨_,?_,A,fun a => ?_,fun g hg a => ?_⟩
  · have ha : (l:ℝ) * (2 * √(E.accept f)) ≤ 4 :=
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans (hu.trans pi_le_four)
    have hh := pow_le_pow_left₀ (by positivity) ha 2
    rw [mul_pow,mul_pow,sq_sqrt hf.le] at hh
    push_cast
    convert mul_le_mul_of_nonneg_right hh (sq_nonneg (t:ℝ)) using 1 <;> ring
  · rw [hA,hc]
    norm_num
  rw [hA]
  exact coin_power hw (survives (E.range g).1 (E.range f).2 hg hu)

end Coherent

end QGCT.Masking
