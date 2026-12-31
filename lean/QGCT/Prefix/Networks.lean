module

public import QGCT.Prefix.Robust

/-!
# Divergence of physical cost for every accurate tensor network
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Filter Matrix QGCT.TensorPricing
variable {E : Type*} [PseudoMetricSpace E] {x y : E} {ε : ℝ}

/-- The two external sites are fixed. Auxiliary graphs and positions can change at every n. -/
def Expensive (ε : ℝ) (x y : E) :=
  ∀ a : ℝ, ∀ᶠ n in atTop, ∀ A : Panel n, Accurate ε (grid D n n ℝ) A →
    ∀ p ∈ networkPrices x y A, a ≤ p

theorem grid_price (K : Type*) [Field K] (x y : E) :
    IsLeast (networkPrices x y (grid D c m K)) (dist x y * bits (seen D c m).card) := by
  simpa only [twoSitePrice, grid_rank] using optimal_networkPrice x y (grid D c m K)

theorem growth (hd : 0 < dist x y) :
    Tendsto (fun b => dist x y * bits b) atTop atTop :=
  Tendsto.const_mul_atTop hd
    (Tendsto.atTop_div_const (Real.log_pos (by norm_num : (1:ℝ) < 2))
       (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem form_iff (hd : 0 < dist x y) : Expensive D ε x y ↔ Survives D ε := by
  constructor
  · intro h b
    filter_upwards [h (dist x y * bits (b+1) + 1)] with n hn A ha
    have hh := hn A ha _ (optimal_networkPrice x y A).1
    rw [twoSitePrice] at hh
    by_contra! hb
    have he : bits A.rank ≤ bits (b+1) := by
      rcases Nat.eq_zero_or_pos A.rank with hr | hr
      · rw [hr,show bits 0 = 0 by simp [bits]]
        exact bits_nonneg _
      exact bits_mono hr (by omega)
    linarith [mul_le_mul_of_nonneg_left he hd.le]
  intro h a
  obtain ⟨b,hb⟩ := ((growth hd).eventually (eventually_ge_atTop a)).exists
  filter_upwards [h (b+1)] with n hn A ha p hp
  refine le_trans ?_ ((optimal_networkPrice x y A).2 hp)
  rw [twoSitePrice]
  rcases Nat.eq_zero_or_pos b with rfl | hp
  · simp only [show bits 0 = 0 by simp [bits], mul_zero] at hb
    exact hb.trans (mul_nonneg hd.le (bits_nonneg _))
  exact hb.trans (mul_le_mul_of_nonneg_left (bits_mono hp ((Nat.le_succ b).trans (hn A ha))) hd.le)

theorem networks (hd : 0 < dist x y) (e : 0 ≤ ε) :
    Expensive sat ε x y ↔ YonedaAI.UniformGoal ∧ ε < 1/2 := by
  rw [form_iff _ hd,sharp_sat e]

theorem networks_exact (hd : 0 < dist x y) :
    YonedaAI.UniformGoal ↔ Expensive sat 0 x y := by
  rw [networks hd le_rfl,and_iff_left (by norm_num : (0:ℝ) < 1/2)]
end QGCT.Prefix
