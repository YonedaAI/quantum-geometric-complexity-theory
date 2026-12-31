module

public import QGCT.Masking.QueryClassicalBudget

/-!
# An adaptive total variation upper bound for quantum bias

Each t-query binary experiment admits a 2t-query adaptive policy
whose transcript distance controls its gap with multiplier
(initial one-norm times the product of gate column one-norms) squared.
Centering the final effect avoids any additional constant.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum
open scoped Classical

namespace Coherent.ClassicalPath

open Cycles (Policy row observed GateCap Controlled)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def centered (A : Module.End ℂ H) := A - (1-A)

theorem center_prob (A : Module.End ℂ H) (x : H) : prob (centered A) x = 2*prob A x - ‖x‖^2 := by
  have hh : prob (centered A) x = prob A x - prob (1-A) x := by
    rw [centered,prob,LinearMap.sub_apply,inner_sub_right,Complex.sub_re]; rfl
  rw [hh,prob_compl]
  ring

theorem center_contract {A : Module.End ℂ H} (ha : A.IsSymmetric) (hb : IsEffect A) (x : H) :
    ‖centered A x‖ ≤ ‖x‖ := by
  apply contraction_of_symmetric (ha.sub (LinearMap.IsSymmetric.one.sub ha))
  intro y
  change -‖y‖^2 ≤ prob (centered A) y ∧ prob (centered A) y ≤ ‖y‖^2
  rw [center_prob]
  constructor <;> linarith [hb y]

variable {n d t c : ℕ} {E : Experiment n t} {B : ℕ → ℝ}
    {L β : ℝ} {f g : BooleanFunction n}

abbrev Atoms (n c : ℕ) := Bool × (Fin c → BitString n)

def rowsAt (f g : BooleanFunction n) (c : ℕ) (j : Atoms n c) :=
  if j.1 then row f c j.2 else row g c j.2

def weights (j : Atoms n c) : ℝ := if j.1 then 1 else -1

theorem counts (f : BooleanFunction n) (c : ℕ) (P : Policy n d) (y : BitString d) :
    P.count f c y =
      ∑ a, if P.consistent (row f c a) y then (1:ℝ) else 0 := by
  unfold Policy.count Cycles.hits
  exact sum_congr rfl fun _ _ => if_congr ⟨fun h i => congrFun h i,fun h => funext h⟩ rfl rfl

theorem variation_rows (f g : BooleanFunction n) (c : ℕ) (P : Policy n d) :
    variation (rowsAt f g c) weights P = P.tv f g c * (2*((2:ℝ)^n)^c) := by
  rw [Policy.tv,div_mul_cancel₀ _ (by positivity)]
  apply sum_congr rfl
  intro y _
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_bool,counts,counts,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [weights,rowsAt,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> ring

def signal (E : Experiment n t) (u : BooleanFunction n) :=
  inner ℂ (evolve E.U t u E.x) (centered E.A (evolve E.U t u E.x))

theorem signal_re (E : Experiment n t) (u : BooleanFunction n) :
    (signal E u).re = 2*E.accept u - 1 := by
  change prob (centered E.A) (queryRun E.x E.U (bitOracle _ u) t) = _
  rw [center_prob,queryRun_norm,E.unit,one_pow]
  rfl

theorem centered_rows (E : Experiment n t) (f g : BooleanFunction n) (c : ℕ) :
    (response (rowsAt f g c) weights (signal E)).re =
      2*(observed E f c - observed E g c) := by
  rw [response,Fintype.sum_prod_type,Fintype.sum_bool,Complex.add_re,Complex.re_sum,Complex.re_sum]
  simp only [rowsAt,weights,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_one,
    Complex.ofReal_neg,one_mul,neg_mul,Complex.neg_re,signal_re]
  rw [sum_neg_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
  unfold observed
  ring

def overhead (E : Experiment n t) (B : ℕ → ℝ) := mass E.x * mass E.x * volume B t

theorem compare (h : Controlled E.U B t) (f g : BooleanFunction n) (c : ℕ) :
    ∃ P : Policy n (2*t), Dense.distance E c f g ≤ overhead E B * P.tv f g c := by
  have hw : PathBound (2*t) (overhead E B) (signal E) :=
    budget (center_contract E.symm E.effect) h E.x E.x
  obtain ⟨P,hp⟩ := hw _ (rowsAt f g c) weights
  have hh := (Complex.abs_re_le_norm _).trans hp
  rw [centered_rows,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),variation_rows] at hh
  refine ⟨P,?_⟩
  rw [Dense.distance,div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem bounded (h : GateCap E L β) (f g : BooleanFunction n) (c : ℕ) :
    ∃ P : Policy n (2*t), Dense.distance E c f g ≤ (L*β^t)^2 * P.tv f g c := by
  obtain ⟨P,hp⟩ := compare h.2 f g c
  refine ⟨P,hp.trans (mul_le_mul_of_nonneg_right ?_ (by unfold Policy.tv; positivity))⟩
  rw [overhead,volume,prod_const,card_range,mul_pow,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg E.x) h.1 _) (sq_nonneg _)

end Coherent.ClassicalPath

end QGCT.Masking
