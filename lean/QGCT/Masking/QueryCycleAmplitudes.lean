module

public import QGCT.Masking.QueryCycleMeasure
public import QGCT.Quantum.Observable

/-!
# How coefficient budgets propagate through a physical measurement

Each amplitude has a parity expansion. The sum of their budgets
propagates through a linear gate at the induced column one-norm.
At the final binary effect only the square of the state budget is
needed, independently of the dimension or sparsity of the effect.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Cycles

variable {n t : ℕ} {L B : ℝ} {I : Type*} [Fintype I]
  {p : BooleanFunction n → EuclideanSpace ℂ I}

def StateBudget (t : ℕ) (L : ℝ) (p : BooleanFunction n → EuclideanSpace ℂ I) :=
  ∃ w : I → ℝ, ∑ i, w i ≤ L ∧ ∀ i, Budget t (w i) (fun f => p f i)

def Entry (A : Module.End ℂ (EuclideanSpace ℂ I)) (i j : I) :=
  A (EuclideanSpace.basisFun I ℂ i) j

def Columns (A : Module.End ℂ (EuclideanSpace ℂ I)) (B : ℝ) :=
  ∀ i, ∑ j, ‖Entry A i j‖ ≤ B

theorem expand_gate (A : Module.End ℂ (EuclideanSpace ℂ I)) (x : EuclideanSpace ℂ I) (j : I) :
    A x j = ∑ i, x i * Entry A i j := by
  have hh := congrArg (fun y => A y j) ((EuclideanSpace.basisFun I ℂ).sum_repr x)
  simpa [map_sum,WithLp.ofLp_sum,Finset.sum_apply,EuclideanSpace.basisFun_repr,Entry] using hh.symm

theorem StateBudget.const (n : ℕ) (x : EuclideanSpace ℂ I) :
    StateBudget 0 (∑ i, ‖x i‖) (fun _ : BooleanFunction n => x) :=
  ⟨_,le_rfl,fun _ => Budget.const 0 _⟩

theorem StateBudget.nonneg (h : StateBudget t L p) : 0 ≤ L := by
  obtain ⟨w,hw,hb⟩ := h
  exact (sum_nonneg (fun i _ => (hb i).nonneg)).trans hw

theorem linear (A : Module.End ℂ (EuclideanSpace ℂ I)) {w : I → ℝ}
    (h : ∀ i, Budget t (w i) (fun f => p f i)) (j : I) :
    Budget t (∑ i, w i * ‖Entry A i j‖) (fun f => A (p f) j) := by
  simp_rw [expand_gate A]
  exact Budget.sum _ (fun i f => p f i * Entry A i j) _ fun i => (h i).scalar _

theorem StateBudget.map (h : StateBudget t L p) {A : Module.End ℂ (EuclideanSpace ℂ I)}
    (hb : 0 ≤ B) (ha : Columns A B) :
    StateBudget t (L*B) (fun f => A (p f)) := by
  obtain ⟨w,hw,hu⟩ := h
  refine ⟨_,?_,linear A hu⟩
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hb)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (ha i) (hu i).nonneg

theorem entry_effect {A : Module.End ℂ (EuclideanSpace ℂ I)} (hs : A.IsSymmetric)
    (he : IsEffect A) (i j : I) : ‖Entry A i j‖ ≤ 1 := by
  have hh (x : EuclideanSpace ℂ I) : -‖x‖^2 ≤ prob A x ∧ prob A x ≤ ‖x‖^2 :=
    ⟨(neg_nonpos.mpr (sq_nonneg _)).trans (he x).1,(he x).2⟩
  let e := EuclideanSpace.basisFun I ℂ
  exact (PiLp.norm_apply_le (A (e i)) j).trans
    ((contraction_of_symmetric hs hh (e i)).trans (e.norm_eq_one i).le)

theorem StateBudget.effect (h : StateBudget t L p)
    {A : Module.End ℂ (EuclideanSpace ℂ I)} (hs : A.IsSymmetric) (he : IsEffect A) :
    Budget (2*t) (L^2) (fun f => (prob A (p f):ℂ)) := by
  have hl := h.nonneg
  obtain ⟨w,hw,hu⟩ := h
  have hh (j : I) : Budget t L (fun f => A (p f) j) := by
    apply (linear A hu j).weaken
    apply le_trans _ hw
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hu i).nonneg (entry_effect hs he i j)
  rw [two_mul,sq]
  apply Budget.real
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  apply (Budget.sum _ (fun i f => A (p f) i * star (p f i)) (fun i => L * w i)
    (fun i => (hh i).mul (hu i).conj)).weaken
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hw hl

end Coherent.Cycles

end QGCT.Masking
