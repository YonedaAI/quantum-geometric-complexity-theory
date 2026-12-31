module

public import QGCT.TensorPricing.Spheres

/-!
# Exact triangle extractions approaching the cut bound

At every positive level the constructions have exact coefficients over
the specified ground field. The limit is taken only in the price.
-/

@[expose] public section
noncomputable section
open Filter
open Real (log)
open scoped Topology

namespace QGCT.TensorPricing.Triangle.Spheres

def level (j : ℕ) : ℕ := 2^(2*(j+3)*(j+2))
def bond (j : ℕ) : ℕ := 2^((j+3)*(j+5))

theorem material (k : ℕ) : (k*(2^k)^2+1 : ℕ) ≤ 2^(3*k) := by
  have hl : 1 ≤ (2^k)^2 := by exact (show 0 < (2^k)^2 by positivity)
  calc
    _ ≤ (k+1)*(2^k)^2 := by rw [add_mul,one_mul]; omega
    _ ≤ 2^k*(2^k)^2 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring

variable {r : ℕ}

theorem sized (K : Type*) [Field K] (j : ℕ) (hr : r ≤ level j) :
    Supports K (bond j) (bond j) (bond j) r := by
  apply supports K (j+3) (2^(j+3)) (t := 2^((j+3)*j))
  · apply (Nat.mul_le_mul_right _ (material (j+3))).trans
    rw [← Nat.pow_add, ← Nat.pow_mul]
    exact le_of_eq (by congr 1; ring)
  · apply hr.trans
    rw [show (2*2^(j+3) : ℕ) = 2^(j+4) by rw [mul_comm, pow_succ _ (j+3)],
      ← Nat.pow_mul, ← Nat.pow_add, level]
    exact le_of_eq (by congr 1; ring)
  · rw [show (4*2^(j+3) : ℕ) = 2^(j+5) by rw [mul_comm, show j+5=j+3+2 by omega,
        Nat.pow_add _ (j+3) 2], ← Nat.pow_mul, bond, mul_comm (j+5)]

theorem level_strict : StrictMono level := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith)

theorem window (i : ℕ) (hr : level i < r) :
    ∃ j : ℕ, i ≤ j ∧ level j < r ∧ r ≤ level (j+1) := by
  have hex : ∃ j : ℕ, r ≤ level (j+1) := by
    refine ⟨r, le_trans Nat.lt_two_pow_self.le ?_⟩
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
  let j := Nat.find hex
  have hj : r ≤ level (j+1) := Nat.find_spec hex
  have hi : i ≤ j := by
    by_contra! h
    exact hr.not_ge (hj.trans (level_strict.monotone h))
  refine ⟨j,hi,?_,hj⟩
  cases h : j with
  | zero => exact lt_of_le_of_lt (level_strict.monotone (Nat.zero_le _)) hr
  | succ k =>
    change Nat.find hex = k+1 at h
    exact Nat.lt_of_not_ge (Nat.find_min hex (m := k) (by omega))

theorem log_bond (j : ℕ) : log (bond j) = ((j:ℝ)+3)*(j+5)*log 2 := by
  rw [bond, Nat.cast_pow, Real.log_pow]
  push_cast
  rfl

theorem log_level (j : ℕ) : log (level j) = 2*((j:ℝ)+3)*(j+2)*log 2 := by
  rw [level, Nat.cast_pow, Real.log_pow]
  push_cast
  rfl

theorem overhead (j : ℕ) (hr : level j < r) :
    log (bond (j+1)) < (1/2 + 4/((j:ℝ)+2))*log r := by
  have hl : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
  have hb : (0 : ℝ) < level j := by unfold level; positivity
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left
    (Real.log_lt_log hb (by exact_mod_cast hr : (level j:ℝ) < r))
    (by positivity : (0:ℝ) < 1/2 + 4/((j:ℝ)+2)))
  rw [log_level, log_bond, Nat.cast_add, Nat.cast_one, ← mul_assoc _ _ (log 2)]
  apply mul_le_mul_of_nonneg_right _ hl.le
  field_simp
  nlinarith [show (0:ℝ) ≤ j by positivity]

/-- The cut-rate upper bound holds for all sufficiently large levels,
not only for a sequence of tensor powers. -/
theorem small_bonds (K : Type*) [Field K] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∃ q : ℕ, Supports K q q q r ∧ log q < (1/2+ε)*log r := by
  obtain ⟨i,hi⟩ := exists_nat_gt (4/ε)
  filter_upwards [eventually_gt_atTop (level i), eventually_gt_atTop 1] with r hr h1
  obtain ⟨j,hj,hlo,hup⟩ := window i hr
  refine ⟨_,sized K _ hup, (overhead j hlo).trans_le ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast h1.le))
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  have hi' := (div_lt_iff₀ he).mp hi
  have hj' : (i:ℝ) ≤ j := by exact_mod_cast hj
  nlinarith only [hi', he, mul_le_mul_of_nonneg_right hj' he.le]

theorem ratio_limit (K : Type*) [Field K] :
    Tendsto (fun r : ℕ => minUnitCost K r / log r) atTop (𝓝 (3/2:ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    filter_upwards [eventually_gt_atTop 1] with r hr
    have hl : 0 < log r := Real.log_pos (by exact_mod_cast hr)
    exact hu.trans ((lt_div_iff₀ hl).mpr (minUnitCost_strict K hr))
  · intro u hu
    filter_upwards [small_bonds K (show 0 < (u-3/2)/3 by linarith),
      eventually_gt_atTop 1] with r hr h1
    obtain ⟨q,hq,hc⟩ := hr
    have hl : 0 < log r := Real.log_pos (by exact_mod_cast h1)
    apply (div_lt_iff₀ hl).mpr
    apply lt_of_le_of_lt ((minUnitCost_isLeast K (by omega : 0 < r)).2
      (show unitCost q q q ∈ unitCosts K r from ⟨_,_,_,hq,rfl⟩))
    unfold unitCost
    linarith only [hc]

end QGCT.TensorPricing.Triangle.Spheres
