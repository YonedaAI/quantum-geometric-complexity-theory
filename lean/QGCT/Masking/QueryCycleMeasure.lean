module

public import QGCT.Masking.QueryCycleBudget

/-!
# Averaged acceptance on c-fold rows and the parity experiments

The complex expansion of a bounded test gives a direct Lipschitz
estimate against the powered sign tensor. A two-branch experiment
attaining the converse for one parity has coefficient budget one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum
open scoped Classical

namespace Coherent.Cycles

variable {n c d t : ℕ} {f g : BooleanFunction n} {a δ : ℝ}
    {u : BooleanFunction n → ℂ}

theorem Budget.real (h : Budget d a u) : Budget d a (fun f => ((u f).re:ℂ)) := by
  have he := (h.add h.conj).scalar ((2:ℂ)⁻¹)
  rw [show (a+a)*‖(2:ℂ)⁻¹‖ = a by norm_num;ring] at he
  convert he using 1
  funext f
  rw [← starRingEnd_apply,Complex.add_conj]
  push_cast
  ring

def evaluateSum (u : BooleanFunction n → ℂ) (f : BooleanFunction n) (c : ℕ) :=
  ∑ a, u (row f c a)

theorem Budget.control (h : Budget d a u) (hδ : 0 ≤ δ)
    (he : ∀ m ≤ d, Close f g c m δ) :
    ‖evaluateSum u f c - evaluateSum u g c‖ ≤ a * δ := by
  induction h with
  | term hm xs z =>
    have hh (v : BooleanFunction n) :
        evaluateSum (fun y => z * ∏ i, (sign (y (xs i)):ℂ)) v c =
          z * ((moment v xs ^ c:ℝ):ℂ) := by
      rw [← row_moment,Complex.ofReal_sum,mul_sum]
      simp only [evaluateSum,Complex.ofReal_prod]
    rw [hh,hh,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (he _ hm xs) (norm_nonneg _)
  | @add a b u v hu hv ih ih' =>
    have hh (v' : BooleanFunction n) : evaluateSum (fun f => u f + v f) v' c =
        evaluateSum u v' c + evaluateSum v v' c := sum_add_distrib
    rw [hh,hh,add_sub_add_comm,add_mul]
    exact (norm_add_le ..).trans (add_le_add ih ih')
  | weaken _ hl ih => exact ih.trans (mul_le_mul_of_nonneg_right hl hδ)

def AcceptanceBudget (E : Experiment n t) (a : ℝ) := Budget (2*t) a (fun v => (E.accept v:ℂ))

def observed (E : Experiment n t) (f : BooleanFunction n) (c : ℕ) :=
  ∑ a, E.accept (row f c a)

theorem AcceptanceBudget.control {E : Experiment n t} (h : AcceptanceBudget E a) (hδ : 0 ≤ δ)
    (he : ∀ m ≤ 2*t, Close f g c m δ) :
    |observed E f c - observed E g c| ≤ a * δ := by
  have hh := Budget.control h hδ he
  simpa only [evaluateSum,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,observed] using hh

def parityTest (s : Plan n) (t : ℕ) : Experiment n t where
  Z := Bool
  x := initial s
  unit := packet_unit _ _
  U := gates s
  A := project (s t)
  symm := project_symm _
  effect := project_bound _

theorem witness_plan (hd : d ≤ 2*t) (xs : Fin d → BitString n) :
    ∃ s : Plan n, AcceptanceBudget (parityTest s t) 1 ∧ ∀ f c,
      2 * observed (parityTest s t) f c = ((2:ℝ)^n)^c + moment f xs ^ c := by
  obtain ⟨s,hs⟩ := plan hd xs
  have he (v : BooleanFunction n) : 2 * (parityTest s t).accept v = 1 + ∏ i, sign (v (xs i)) :=
    (run_prob s v t).trans (congrArg (1+·) (hs v))
  refine ⟨s,?_,fun v c => ?_⟩
  · have hh := (Budget.const (2*t) (1/2)).add (Budget.term hd xs (1/2))
    rw [show ‖(1/2:ℂ)‖ + ‖(1/2:ℂ)‖ = 1 by norm_num] at hh
    unfold AcceptanceBudget
    convert hh using 1
    funext v
    rw [← Complex.ofReal_prod]
    have hu := congrArg Complex.ofReal (he v)
    push_cast at hu
    push_cast
    linear_combination (norm := ring) hu/2
  rw [observed,mul_sum]
  simp only [he,sum_add_distrib,row_moment,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]

theorem witness (hd : d ≤ 2*t) (xs : Fin d → BitString n) :
    ∃ E : Experiment n t, AcceptanceBudget E 1 ∧ ∀ f c,
      2 * observed E f c = ((2:ℝ)^n)^c + moment f xs ^ c := by
  obtain ⟨s,hs,he⟩ := witness_plan hd xs
  exact ⟨_,hs,he⟩

end Coherent.Cycles

end QGCT.Masking
