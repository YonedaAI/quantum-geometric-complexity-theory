module

public import QGCT.Factorization.Spread

/-!
# Midpoints preserve comparisons across disjoint intervals
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A mean inherits every linear upper bound on the indicated interval. -/
def Mean (x : ℕ → H) (a n : ℕ) (u : H) : Prop :=
  ∀ z : H, ∀ r : ℝ, (∀ i, a ≤ i → i < a+n → ⟪x i,z⟫ ≤ r) → ⟪u,z⟫ ≤ r

variable {x y : ℕ → H} {a b n N : ℕ} {u v : H}

theorem Mean.le (hu : Mean x a n u) (z : H) (r : ℝ)
    (h : ∀ i, a ≤ i → i < a+n → r ≤ ⟪x i,z⟫) : r ≤ ⟪u,z⟫ := by
  have hl := hu (-z) (-r) (by
    intro i hi hj
    rw [inner_neg_right]
    exact neg_le_neg (h i hi hj))
  rwa [inner_neg_right,neg_le_neg_iff] at hl

theorem Mean.extend (hu : Mean x a n u) (ha : b ≤ a) (hb : a+n ≤ b+N) :
    Mean x b N u := by
  intro z r h
  exact hu z r (fun i hi hj => h i (ha.trans hi) (hj.trans_le hb))

def half (u v : H) := (2:ℝ)⁻¹ • (u+v)

theorem Mean.mid (hu : Mean x a n u) (hv : Mean x a n v) : Mean x a n (half u v) := by
  intro z r h
  rw [half, real_inner_smul_left,inner_add_left]
  linarith only [hu z r h,hv z r h]

theorem Mean.cross {w z : H} {ε : ℝ} (hs : Ordered x y N ε)
    (hu : Mean x a n u) (hv : Mean y a n v) (hw : Mean x b n w) (hz : Mean y b n z)
    (hab : a+n ≤ b) (hb : b+n ≤ N) : |⟪u,z⟫| ≤ ε ∧ 1-ε ≤ ⟪w,v⟫ := by
  refine ⟨abs_le.mpr ⟨hu.le z _ ?_, hu z _ ?_⟩, hw.le v _ ?_⟩
  · intro i _ hi
    rw [real_inner_comm]
    apply hz.le
    intro j hj hnj
    rw [real_inner_comm]
    exact (abs_le.mp (hs i j (by omega) (by omega)).1).1
  · intro i _ hi
    rw [real_inner_comm]
    apply hz
    intro j hj hnj
    rw [real_inner_comm]
    exact (abs_le.mp (hs i j (by omega) (by omega)).1).2
  intro j hj hnj
  rw [real_inner_comm]
  apply hv.le
  intro i _ hi
  rw [real_inner_comm]
  exact (hs i j (by omega) (by omega)).2

theorem half_energy (u v : H) :
    4 * ‖half u v‖^2 + ‖u-v‖^2 = 2*(‖u‖^2 + ‖v‖^2) := by
  rw [half,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith only [parallelogram_law_with_norm ℝ u v]
end QGCT.Factorization
