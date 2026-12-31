module

public import QGCT.Jets.Observe
public import QGCT.Jets.Indexed
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Matrix

/-!
# Square certificates excluding arbitrary finite-dimensional recurrence families
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets


namespace Index

variable {d : ℕ} {u : ℕ → ℝ}

def inspection (q : Fin d → Rule) (t : Fin d → ℕ) (v : ℕ → ℝ) :=
  (Matrix.of fun i j => atTime (q j) v (t i)).det

open Polynomial

theorem combine (q : Fin d → Rule) (c : Fin d → ℝ) (v : ℕ → ℝ) (n : ℕ) :
    atTime (∑ j, c j • q j) v n = ∑ j, c j * atTime (q j) v n := by
  unfold atTime
  rw [eval_map,eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : c j • q j = (MvPolynomial.C (c j) : Coef) • q j := by
    rw [← smul_one_smul Coef (c j) (q j),MvPolynomial.smul_eq_C_mul,mul_one]
  rw [hs,eval₂_smul,MvPolynomial.eval_C,eval_map]

theorem square (hu : ¬Indexed u) {q : Fin d → Rule} (hq : LinearIndependent ℝ q) (N : ℕ) :
    ∃ t : Fin d → ℕ, (∀ j, N ≤ t j) ∧ inspection q t u ≠ 0 := by
  let v := fun (i : {n : ℕ // N ≤ n}) j => atTime (q j) u i.val
  have hv (c : Fin d → ℝ) (h : ∀ i, ∑ j, c j * v i j = 0) : c = 0 := by
    have he : ∑ j, c j • q j = 0 := by
      by_contra hne
      apply hu
      refine ⟨_,hne,?_⟩
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [combine]
      exact h ⟨n,hn⟩
    exact funext (Fintype.linearIndependent_iff.mp hq c he)
  obtain ⟨t,ht⟩ := observe v hv
  exact ⟨fun j => (t j).val,fun j => (t j).property,ht⟩

theorem continuous_time (p : Rule) (n : ℕ) : Continuous (fun v => atTime p v n) := by
  have hs : Continuous (fun v : ℕ → ℝ => shifts v n) :=
    continuous_pi fun j => continuous_apply (n+j)
  simp_rw [atTime,eval_map,eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun j _ =>
    ((MvPolynomial.continuous_eval (p.coeff j)).comp hs).mul continuous_const

theorem continuous_inspection (q : Fin d → Rule) (t : Fin d → ℕ) :
    Continuous (inspection q t) := by
  unfold inspection
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => continuous_time _ _

end Index
end QGCT.Jets
