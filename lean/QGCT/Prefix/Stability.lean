module

public import QGCT.Prefix.Physical

/-!
# The half-error threshold survives raw, amplified Born probabilities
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

/-- Every realization of an entrywise approximation to the observed panel is costly. -/
def PhysicalCost (ε : ℝ) (x y : E) :=
  ∀ a : ℝ, ∀ᶠ n in atTop, ∀ A : Panel n, Accurate ε (photo D n n) A →
    ∀ p ∈ networkPrices x y A, a ≤ p

theorem flat_price (x y : E) (n : ℕ) : (0:ℝ) ∈ networkPrices x y (flat n) := by
  have h := (optimal_networkPrice x y (flat n)).1
  have h0 : bits (flat n).rank = 0 := by
    have hb := flat_rank n
    rcases Nat.eq_zero_or_pos (flat n).rank with h|h
    · simp [h,bits]
    simp [show (flat n).rank = 1 by omega, bits]
  rwa [twoSitePrice,h0,mul_zero] at h

theorem physical_upper (h : PhysicalCost D ε x y) : ε < 1/2 := by
  by_contra! he
  obtain ⟨n,hn⟩ := (h 1).exists
  exact (by norm_num : ¬(1:ℝ) ≤ 0) (hn _ (photo_flat D he n n) _ (flat_price x y n))

theorem from_physical (e : 0 < ε) (h : PhysicalCost D ε x y) :
    Expensive D 0 x y := by
  intro a
  filter_upwards [h a, fading D e] with n hn he A ha p hp
  apply hn A _ p hp
  intro i j
  have heq : A i j = grid D n n ℝ i j :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (ha i j))
  rw [heq,abs_sub_comm]
  exact he i j

theorem to_physical {η : ℝ} (gap : ε < η) (h : Expensive D η x y) :
    PhysicalCost D ε x y := by
  intro a
  filter_upwards [h a, fading D (sub_pos.mpr gap)] with n hn he A ha
  exact hn A (join_accuracy he ha (by linarith))

theorem physical (hd : 0 < dist x y) (e : 0 < ε) :
    PhysicalCost sat ε x y ↔ YonedaAI.UniformGoal ∧ ε < 1/2 := by
  constructor
  · exact fun h => ⟨(networks_exact hd).mpr (from_physical sat e h), physical_upper sat h⟩
  rintro ⟨h,he⟩
  obtain ⟨η, hl,hu⟩ := exists_between he
  exact to_physical sat hl ((networks hd (e.trans hl).le).mpr ⟨h,hu⟩)
end QGCT.Prefix
