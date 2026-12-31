module

public import QGCT.TensorPricing.GraphRigidity
public import QGCT.BooleanSemantics.BalancedCut
public import QGCT.Transfer.Phase

/-!
# Two applications of graph-network optimality

For the pointed phase tensor the exact network price records the number
of accepting witnesses. For a balanced partition of arc coordinates, the
two-site communication matrix of a cycle-sandwich predicate requires
linear weighted length at fixed positive terminal separation.

The second assertion concerns a prescribed two-site matrix realization.
It imposes no such realization on a general circuit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace QGCT.Phase

open TensorPricing

variable {P W : Type*} [PseudoMetricSpace P] [Fintype W] [DecidableEq W]

theorem optimal_pointed_network (a b : P) (f : W → Bool) :
    IsLeast (networkPrices a b (pointed f)) (dist a b * bits (count f + 1)) := by
  rw [← price_eq]
  exact optimal_networkPrice a b _

theorem optimal_pointed_binary_network (a b : P) (f : W → Bool) :
    IsLeast (binaryNetworkPrices a b (pointed f)) (dist a b * Nat.clog 2 (count f + 1)) := by
  rw [← rank_pointed f]
  exact optimal_binaryNetworkPrice a b _

/-- The network minimum expressed directly by the verifier's Born mass. -/
theorem optimal_pointed_born [Nonempty W] (a b : P) (f : W → Bool) :
    IsLeast (networkPrices a b (pointed f))
      (dist a b * (Real.log (Fintype.card W * born f + 1) / Real.log 2)) := by
  have h := optimal_pointed_network a b f
  rw [born_mass]
  simpa only [bits, Nat.cast_add, Nat.cast_one] using h

theorem zero_pointed_network_iff (a b : P) (hab : 0 < dist a b) (f : W → Bool) :
    0 ∈ networkPrices a b (pointed f) ↔ ∀ i, f i = false := by
  constructor
  · intro h i
    have hu := (optimal_networkPrice a b (pointed f)).2 h
    exact Bool.eq_false_iff.mpr fun he => ((price_pos_iff hab f).mpr ⟨i,he⟩).not_ge hu
  · intro h
    have hn : count f = 0 := Nat.eq_zero_of_not_pos fun hp => by
      obtain ⟨i,hi⟩ := (count_pos f).mp hp
      simp [h] at hi
    simpa [hn] using (optimal_pointed_network a b f).1

end QGCT.Phase

namespace QGCT.BooleanSemantics

open TensorPricing Cslib

variable {m : ℕ} {D : Finset (Fin (m * m))} {f : BooleanFunction (m * m)}
    {K P V E : Type*} [Field K] [PseudoMetricSpace P]

/-- A real-valued counterpart to the integral interface bound. -/
theorem Balanced.log_rank_lower (h : Balanced D) (K : Type*) [Field K] (hf : CycleSandwich f) :
    (m : ℝ) - 4 - TensorPricing.bits m / 2 ≤ TensorPricing.bits (cutMatrix K D f).rank := by
  have h4 : TensorPricing.bits 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, bits_pow, bits_two]
    norm_num
  have h8 : TensorPricing.bits 8 = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, bits_pow, bits_two]
    norm_num
  let r := (cutMatrix K D f).rank
  change _ ≤ TensorPricing.bits r
  by_cases hm : 6 ≤ m
  · have hp : 0 < m := by omega
    have hc : m.choose (m / 2) ≤ 8 * r := h.choose_le_rank K hf hm
    have hr : 0 < r := by
      have hn := Nat.choose_pos (show m / 2 ≤ m by omega)
      omega
    have hu : 4 ^ m ≤ 4 * m * (8 * r) ^ 2 :=
      (four_pow_le_choose_sq hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))
    have hb := bits_mono (by positivity) hu
    rw [bits_pow, h4, bits_mul (by positivity) (by positivity),
      bits_mul (by decide) hp, h4, bits_pow, bits_mul (by decide) hr, h8] at hb
    norm_num at hb
    linarith
  · have hr := bits_nonneg r
    by_cases h5 : m = 5
    · have hu := bits_mono (by decide : 0 < 4) (show 4 ≤ m by omega)
      rw [h4] at hu
      have he : (m : ℝ) = 5 := by exact_mod_cast h5
      linarith
    · have hu : (m : ℝ) ≤ 4 := by exact_mod_cast (show m ≤ 4 by omega)
      linarith [bits_nonneg m]

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- All finite graph realizations owe the same balanced-cut lower bound,
even with auxiliary vertices in arbitrary positions. -/
theorem Balanced.network_cost_lower (h : Balanced D) (hf : CycleSandwich f)
    (G : Network V E (BitString (m * m)) (BitString (m * m)) K) (p : V → P)
    (he : G.contract = cutMatrix K D f) :
    dist (p G.left) (p G.right) * ((m : ℝ) - 4 - TensorPricing.bits m / 2) ≤ G.cost p := by
  have hu := G.price_le_cost p
  rw [he, twoSitePrice] at hu
  exact (mul_le_mul_of_nonneg_left (h.log_rank_lower K hf) dist_nonneg).trans hu

/-- Every separating network cut carries enough whole bits, in addition
to the total weighted-length bound. -/
theorem Balanced.network_cut_lower (h : Balanced D) (hf : CycleSandwich f)
    (G : Network V E (BitString (m * m)) (BitString (m * m)) K)
    (he : G.contract = cutMatrix K D f) (s : V → Bool)
    (hl : s G.left = true) (hr : s G.right ≠ true) :
    m ≤ (∑ e with G.Cross s e, Nat.clog 2 (G.dim e)) + 4 + Nat.clog 2 m / 2 := by
  have hu := G.clog_rank_le_cut s hl hr
  rw [he, Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at hu
  exact h.bits_of_rank_le hf hu

end QGCT.BooleanSemantics
