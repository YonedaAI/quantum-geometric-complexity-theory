module

public import QGCT.Jets.Index

/-!
# Eliminating polynomial time dependence from a shift relation

This step is independent of the underlying sequence. No regularity,
asymptotic expansion or lower bound for its values is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

namespace Index

open Polynomial

variable (a : Action)

def eliminate (q : Rule) (b : ℕ) :=
  C q.leadingCoeff * next a b q - C (push a b q.leadingCoeff) * q

variable {q : Rule} {b : ℕ} {x : ℕ → ℕ → ℝ}

theorem Relation.eliminate_rule (h : Relation q x) (hx : Follows a x) (b : ℕ) :
    Relation (eliminate a q b) x := by
  filter_upwards [h,(tendsto_add_atTop_nat b).eventually h] with n hn hn'
  have ht : test (next a b q) x n = 0 := (move_time a q hx b n).trans hn'
  unfold test at *
  rw [eliminate,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,eval_sub,eval_mul,
    eval_mul,ht,hn,mul_zero,mul_zero,sub_zero]

theorem reduce_degree (hq : q ≠ 0) (hd : q.natDegree ≠ 0) (b : ℕ) :
    (eliminate a q b).natDegree < q.natDegree := by
  have hl : push a b q.leadingCoeff ≠ 0 := fun he =>
    (leadingCoeff_ne_zero.mpr hq) (push_inj a b (he.trans (map_zero (push a b)).symm))
  have hh := natDegree_map_of_leadingCoeff_ne_zero (push a b) hl
  have he : (next a b q).natDegree = q.natDegree := by rw [next,natDegree_taylor,hh]
  have hle : (eliminate a q b).natDegree ≤ q.natDegree :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans he.le)
      (natDegree_C_mul_le _ _))
  apply lt_of_le_of_ne hle
  intro h
  have hcoeff : (next a b q).coeff q.natDegree = push a b q.leadingCoeff := by
    rw [← he]
    change (next a b q).leadingCoeff = _
    rw [next,leadingCoeff_taylor,leadingCoeff_map_of_injective (push_inj a b)]
  have hz : (eliminate a q b).leadingCoeff = 0 := by
    rw [leadingCoeff,h,eliminate,coeff_sub,coeff_C_mul,coeff_C_mul,hcoeff]
    exact sub_eq_zero.mpr (mul_comm _ _)
  apply hd
  rw [← h,leadingCoeff_eq_zero.mp hz,natDegree_zero]

theorem survives (hb : 0 < b) (hd : q.natDegree ≠ 0)
    {v : ℕ → ℝ} (hv : shifts v b = v) (hc : MvPolynomial.eval v q.leadingCoeff ≠ 0) :
    eliminate a q b ≠ 0 := by
  intro he
  have h : C (MvPolynomial.eval v q.leadingCoeff) ≠ (0 : ℝ[X]) :=
    fun he => hc (C_injective (he.trans C_0.symm))
  have ht : MvPolynomial.eval v (push a b q.leadingCoeff) = MvPolynomial.eval v q.leadingCoeff :=
    DFunLike.congr_fun ((after a b v).trans (by rw [a.periodic hv])) _
  have hm := congrArg (fun p : Rule => p.map (MvPolynomial.eval v)) (sub_eq_zero.mp he)
  simp only [Polynomial.map_mul,Polynomial.map_C,ht,move,a.periodic hv] at hm
  have hn := fixed hb (mul_left_cancel₀ h hm)
  exact hd ((natDegree_map_of_leadingCoeff_ne_zero _ hc).symm.trans
    ((congrArg natDegree hn).trans (natDegree_C _)))

end Index

end QGCT.Jets
