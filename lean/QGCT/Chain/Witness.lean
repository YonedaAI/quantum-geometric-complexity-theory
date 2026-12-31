module

public import QGCT.Chain.Gaps

/-!
# Extract one fresh column at every zero-error increment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Chain

open Matrix
variable {I J : Type*} [LinearOrder I] [Fintype J]
variable {U A : Matrix I J ℝ} {w : J → ℝ} {ε : ℝ}

variable {s : Finset I} {k : ℕ}

omit [LinearOrder I] in
theorem zero_close (hc : Close (fun _ => 1) 0 U A) : U = A := by
  ext i j
  have h : |U i j - A i j| ≤ 0 := by
    have h' := hc i
    simp only [cost,one_mul,Pi.sub_apply,row_apply] at h'
    exact (single_le_sum (f:=fun b => |U i b-A i b|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans h'
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem separate [Fintype I] (h : Nested U) (hk : k ≤ U.rank) :
    ∃ s : Finset I, s.card = k ∧ Pack (fun _ => 1) 0 U s := by
  obtain ⟨s,A,hp,hc,hr⟩ := realize h (w:=fun _ => 1) (fun _ => zero_le_one) le_rfl
  rw [←zero_close hc] at hr
  obtain ⟨t,hsub,he⟩ := exists_subset_card_eq (hk.trans hr)
  exact ⟨t,he, fun i hi => hp.1 i (hsub hi),fun i hi j hj => hp.2 i (hsub hi) j (hsub hj)⟩

theorem fresh (h : Nested U) (hp : Pack (fun _ => 1) 0 U s) (i : s) :
    ∃ j, U i j = 1 ∧ ∀ a ∈ s, a < i.val → U a j = 0 := by
  have hc : Close (fun _ => 1) 0 U U := by intro a; simp [cost]
  obtain ⟨v,u,_,hv,he⟩ := new_step h (fun _ => zero_le_one) hp hc i
  by_cases hh : ∃ j, v j ≠ 0
  · obtain ⟨j,hj⟩ := hh
    exact ⟨j,hv j hj⟩
  have hz : v = 0 := funext (not_exists_not.mp hh)
  rw [hz] at he
  simp only [cost,one_mul,Pi.zero_apply,abs_zero,sum_const_zero] at he
  exact ((sum_nonneg (fun _ _ => abs_nonneg _)).not_gt he).elim

/-- Move weights from selected increments to their coordinate witnesses. -/
def push {K : Type*} [Fintype K] (f : K → J) (p : K → ℝ) (j : J) :=
  ∑ a, if f a = j then p a else 0

variable {K : Type*} [Fintype K] (f : K → J) (p : K → ℝ)

omit [Fintype J] in
theorem push_nonneg (hp : ∀ i, 0 ≤ p i) : ∀ j, 0 ≤ push f p j :=
  fun _ => sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl

theorem push_one (hp : ∑ i, p i = 1) : ∑ j, push f p j = 1 := by
  unfold push
  rw [sum_comm]
  simpa

omit [LinearOrder I] in
theorem push_mass (U : Matrix I J ℝ) (i : I) :
    mass (push f p) U i = ∑ a, p a * U i (f a) := by
  unfold mass push
  simp only [Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]
end QGCT.Chain
