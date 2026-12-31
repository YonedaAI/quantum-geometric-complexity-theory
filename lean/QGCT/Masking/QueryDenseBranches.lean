module

public import QGCT.Masking.QueryDenseProfile

/-!
# A branching lower bound for every successful coherent experiment

Count the base-two support allowance of the initial vector and of
each column of each gate in the computational basis. A detecting
experiment must spend a linear number of such bits, including two
bits per query, even with an arbitrary dense final effect.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Noise
open scoped Classical

namespace Coherent.Dense

variable {I : Type*} [Fintype I] {k n c m d q : ℕ} {E : Experiment n k}
    {b z : ℝ} {f g : BooleanFunction n} {p : ℕ → ℕ}

def Support (x : EuclideanSpace ℂ I) (q : ℕ) := #{i | x i ≠ 0} ≤ 2^q

theorem Support.mass {x : EuclideanSpace ℂ I} (hs : Support x q) (hx : ‖x‖ = 1) :
    (∑ i, ‖x i‖)^2 ≤ (2:ℝ)^q := by
  let S := univ.filter fun i => x i ≠ 0
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖x i‖)
  have hl : ∑ i ∈ S, ‖x i‖ = ∑ i, ‖x i‖ :=
    sum_filter_of_ne fun i _ hi => norm_ne_zero_iff.mp hi
  have hv : ∑ i ∈ S, ‖x i‖^2 = 1 := by
    rw [show ∑ i ∈ S, ‖x i‖^2 = ∑ i, ‖x i‖^2 from
      sum_filter_of_ne fun i _ hi h => hi (by simp [h]),← EuclideanSpace.norm_sq_eq,hx,one_pow]
  simp only [one_mul,one_pow,hl,sum_const,nsmul_eq_mul,mul_one,hv] at hh
  exact hh.trans (by exact_mod_cast (show #S ≤ 2^q from hs))

def Branches (E : Experiment n k) (q : ℕ) (p : ℕ → ℕ) :=
  Support E.x q ∧ ∀ j < k, ∀ i,
    Support (E.U j (EuclideanSpace.basisFun ((BitString n × E.Z) × Bool) ℂ i)) (p j)

theorem Branches.control (h : Branches E q p) :
    Cycles.Controlled E.U (fun j => Real.sqrt (2^p j)) k := by
  refine fun j hj => ⟨Real.sqrt_nonneg _,fun i => ?_⟩
  apply Real.le_sqrt_of_sq_le
  exact (h.2 j hj i).mass ((E.U j).norm_map _ |>.trans
    ((EuclideanSpace.basisFun _ ℂ).norm_eq_one i))

theorem Branches.bound (h : Branches E q p) :
    Cycles.AcceptanceBudget E (2^(q + 2*k + ∑ j ∈ range k, p j)) := by
  apply Cycles.Budget.weaken (Cycles.budget E h.control)
  rw [Cycles.pathMass,mul_pow,← prod_pow]
  have hh : ∏ j ∈ range k, (2*Real.sqrt (2^p j))^2 =
      (2:ℝ)^(2*k) * 2^(∑ j ∈ range k, p j) := by
    simp only [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^p _),prod_mul_distrib,
      prod_const,card_range,prod_pow_eq_pow_sum,pow_mul]
  rw [hh,pow_add,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.1.mass E.unit) (by positivity)

theorem Quiet.branching (h : Quiet g m c d z) (hb : 0 < b) (hz : b < z)
    (he : edits f g ≤ m) (hk : 2*k ≤ d) (hE : 1/b^n < distance E c g f)
    (hp : Branches E q p) :
    n * Real.log (z/b) < (q + 2*k + ∑ j ∈ range k, p j:ℕ) * Real.log 2 := by
  have hu := h.large hb (hb.trans hz) he hk hE hp.bound
  have hl : 0 < z := hb.trans hz
  have hv := Real.log_lt_log (by positivity) hu
  rwa [Real.log_pow,Real.log_pow] at hv

theorem Quiet.linear (h : Quiet g m c d z) (hb : 0 < b) (hz : b < z)
    (he : edits f g ≤ m) (hk : 2*k ≤ d) (hE : 1/b^n < distance E c g f)
    (hp : Branches E q p) {J : ℕ} (hj : (2:ℝ) ≤ (z/b)^J) :
    n < J * (q + 2*k + ∑ j ∈ range k, p j) := by
  have hu := h.large hb (hb.trans hz) he hk hE hp.bound
  have hv := hu.trans_le (pow_le_pow_left₀ (by norm_num) hj _)
  rw [← pow_mul] at hv
  exact (pow_lt_pow_iff_right₀ ((one_lt_div hb).mpr hz)).mp hv

end Coherent.Dense

end QGCT.Masking
