module

public import QGCT.Jets.LogAxis
public import QGCT.Jets.Finite

/-!
# Recurrence dichotomy for the original observations
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Polynomial Finset

def Recurrence (u : ℕ → ℝ) :=
  ∃ q : MvPolynomial ℕ ℝ, q ≠ 0 ∧ ∀ᶠ m in atTop, MvPolynomial.eval (shifts u m) q = 0

def Linear (u : ℕ → ℝ) :=
  ∃ q : ℝ[X], q ≠ 0 ∧ ∀ m, ∑ r ∈ q.support, q.coeff r * u (m+r) = 0

theorem Linear.recurrent {u : ℕ → ℝ} (h : Linear u) : Recurrence u := by
  obtain ⟨q,hq,he⟩ := h
  let z := fun r m => u (m+r)
  have hn : ¬AlgebraicIndependent ℝ z :=
    fun hh => finite_obstruction hq he hh.linearIndependent
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨p,hp,hne⟩ := hn
  refine ⟨p,hne,Eventually.of_forall fun m => ?_⟩
  exact (at_point z p m).symm.trans (congrFun hp m)

namespace Law

variable {p g : ℕ → ℝ} (h : Law p g)
include h

theorem moment_sum (n : ℕ) :
    HasSum (fun j => p j * g j ^ n) (moments p g n) :=
  (Summable.of_nonneg_of_le (fun j => mul_nonneg (h.nonnegative _) (pow_nonneg (h.lo j) n))
    (fun j => mul_le_of_le_one_right (h.nonnegative _) (pow_le_one₀ (h.lo j) (h.hi j).le))
    h.fin).hasSum

theorem shift_zero {q : ℝ[X]} (hr : ∀ j, p j ≠ 0 → eval (g j) q = 0) (n : ℕ) :
    ∑ r ∈ q.support, q.coeff r * moments p g (n+r) = 0 := by
  have hs := hasSum_sum (s := q.support)
    (fun r _ => (h.moment_sum (n+r)).mul_left (q.coeff r))
  apply HasSum.unique hs
  refine hasSum_zero.congr_fun fun j => ?_
  change ∑ r ∈ q.support, q.coeff r * (p j * g j ^ (n+r)) = 0
  calc
    _ = p j * g j^n * eval (g j) q := by
      rw [eval_eq_sum,sum_def,mul_sum]
      apply sum_congr rfl
      intro r _
      rw [pow_add]
      ring
    _ = 0 := by by_cases hj : p j = 0 <;> simp [hj,hr j]

theorem finite_linear {K : ℕ} (hk : ∀ k, p k ≠ 0 → k ≤ K) :
    Linear (moments p g) :=
  ⟨annihilator g K,annihilator_ne g K,h.shift_zero fun _ he => annihilator_root g (hk _ he)⟩

theorem drop_zero : Law (fun k => p (k+1)) (fun k => g (k+1)) := by
  refine ⟨⟨fun i j he => h.mono (Nat.succ_lt_succ he),fun _ => h.lo _,
    fun _ => h.hi _,h.limit.comp (tendsto_add_atTop_nat 1)⟩,
    fun _ => h.nonnegative _,(summable_nat_add_iff 1).mpr h.fin,?_⟩
  have he := h.fin.tsum_eq_zero_add
  linarith [h.nonnegative 0,h.cap]

theorem full_no_recurrence (hp : ∀ k, 0 < p k) (hz : g 0 = 0) :
    ¬Recurrence (moments p g) := by
  rintro ⟨q,hq,he⟩
  have hg (k : ℕ) : 0 < g (k+1) := hz ▸ h.mono (Nat.succ_pos k)
  apply hq
  apply h.drop_zero.no_recurrence (fun k => hp (k+1)) hg
  filter_upwards [he,eventually_gt_atTop 0] with m hm hm'
  have hh : shifts (moments (fun k => p (k+1)) (fun k => g (k+1))) m =
      shifts (moments p g) m := by
    funext r
    have hsum := (h.moment_sum (m+r)).summable.tsum_eq_zero_add
    simp only [shifts,moments]
    simpa only [hz,zero_pow (show m+r ≠ 0 by omega),mul_zero,zero_add] using hsum.symm
  rwa [hh]

end Law
end QGCT.Jets
