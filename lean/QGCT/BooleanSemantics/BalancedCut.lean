module

public import QGCT.BooleanSemantics.BinomialWeight
public import QGCT.BooleanSemantics.Completions
import Mathlib.Tactic.Ring

/-!
# Every balanced arc cut requires a linear number of shared bits

There are at least one eighth as many distinct block pairs on spanning cycles
as the middle binomial coefficient. The same lower bound therefore holds for
both the number of accepting rectangles and the rank over any field. The two
parties may split the nondiagonal arcs in any way into equal halves.

These are restrictions on a prescribed interface. They do not impose an
interface of this kind on arbitrary Boolean circuits.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Equiv Finset Cslib

variable {m b : ℕ} {D : Finset (Fin (m * m))} {f : BooleanFunction (m * m)}

private theorem block_weight_le (D : Finset (Fin (m * m)))
    (B : Finset (Fin m) × Finset (Fin m)) :
    (∑ σ ∈ cyclesOn univ with blocks D σ = B, m.choose (tails D σ).card) ≤
      2 * (m - 1).factorial := by
  have h := choose_mul_card_cyclesOn_image_le B.1 B.2
  rw [Fintype.card_fin, card_cyclesOn, card_univ, Fintype.card_fin] at h
  have he (σ) (hσ : σ ∈ (cyclesOn univ).filter (fun σ => blocks D σ = B)) :
      m.choose (tails D σ).card = m.choose B.1.card := by
    have ht : tails D σ = B.1 := congrArg Prod.fst (mem_filter.mp hσ).2
    rw [ht]
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro σ hσ
  obtain ⟨hc, hb⟩ := mem_filter.mp hσ
  have ht : tails D σ = B.1 := congrArg Prod.fst hb
  have hi : (tails D σ).image σ = B.2 := congrArg Prod.snd hb
  exact mem_filter.mpr ⟨hc, ht ▸ hi⟩

/-- Grouping by the two blocks and counting completions gives an upper
bound on total binomial weight for every partition. -/
theorem binomial_weight_le (D : Finset (Fin (m * m))) :
    (∑ σ ∈ cyclesOn univ, m.choose (tails D σ).card) ≤
      (cycleBlocks D).card * (2 * (m - 1).factorial) := by
  have hm : ∀ σ ∈ cyclesOn univ, blocks D σ ∈ cycleBlocks D :=
    fun σ hσ => mem_image_of_mem _ hσ
  rw [← sum_fiberwise_of_maps_to hm]
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul (cycleBlocks D) _ _ (fun B _ => block_weight_le D B)

/-- Counting bound for every balanced partition of the nondiagonal arcs. -/
theorem Balanced.choose_le_blocks (h : Balanced D) (hm : 6 ≤ m) :
    m.choose (m / 2) ≤ 8 * (cycleBlocks D).card := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (m - 1))
  exact (h.binomial_weight hm).trans ((Nat.mul_le_mul_left 4 (binomial_weight_le D)).trans
    (le_of_eq (by ring)))

/-- All predicates accepting the cycle matrices and rejecting non-Hamiltonian
inputs satisfy this rank lower bound. -/
theorem Balanced.choose_le_rank (h : Balanced D) (K : Type*) [Field K]
    (hf : CycleSandwich f) (hm : 6 ≤ m) :
    m.choose (m / 2) ≤ 8 * (cutMatrix K D f).rank :=
  (h.choose_le_blocks hm).trans (Nat.mul_le_mul_left _ (blocks_card_le_rank K hf))

/-- A matching lower bound on the number of rectangles. -/
theorem RectangleCover.balanced_choose_le {κ : Type*} [Fintype κ]
    (hc : RectangleCover D f κ) (hf : CycleSandwich f) (h : Balanced D) (hm : 6 ≤ m) :
    m.choose (m / 2) ≤ 8 * Fintype.card κ :=
  (h.choose_le_blocks hm).trans (Nat.mul_le_mul_left _ (hc.blocks_card_le hf))

/-- A squared version of the central binomial estimate, including odd orders. -/
theorem four_pow_le_choose_sq (hm : 0 < m) :
    4 ^ m ≤ 4 * m * (m.choose (m / 2)) ^ 2 := by
  rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [← two_mul] at hn
    subst m
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_mul]
    exact (pow_le_mul_centralBinom_sq n (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  · subst m
    rw [show (2 * n + 1) / 2 = n by omega]
    have hc : (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        Nat.choose, Nat.choose_symm_half, two_mul ((2 * n + 1).choose n)]
    have h := pow_le_mul_centralBinom_sq (n + 1) (by omega)
    rw [hc] at h
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      4 * 4 ^ (2 * n + 1) = 16 ^ (n + 1) := by rw [pow_succ, pow_mul, pow_succ]; ring
      _ ≤ 4 * (n + 1) * (2 * (2 * n + 1).choose n) ^ 2 := h
      _ ≤ 4 * (2 * n + 1) * (2 * (2 * n + 1).choose n) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 4 * (4 * (2 * n + 1) * ((2 * n + 1).choose n) ^ 2) := by ring

/-- Convert a central binomial lower bound with factor eight into bits. -/
theorem bits_of_choose_le_eight_mul_pow (hm : 0 < m)
    (h : m.choose (m / 2) ≤ 8 * 2 ^ b) : m ≤ b + 4 + Nat.clog 2 m / 2 := by
  have he : 2 ^ (2 * m) ≤ 2 ^ (2 * b + 8 + Nat.clog 2 m) := by
    calc
      2 ^ (2 * m) = 4 ^ m := by rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl]
      _ ≤ 4 * m * (m.choose (m / 2)) ^ 2 := four_pow_le_choose_sq hm
      _ ≤ 4 * 2 ^ Nat.clog 2 m * (8 * 2 ^ b) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
          (Nat.pow_le_pow_left h _)
      _ = 2 ^ (2 * b + 8 + Nat.clog 2 m) := by
        rw [pow_add, pow_add, mul_comm 2 b, pow_mul]
        ring
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  omega

private theorem small_order_bits (hm : m < 6) : m ≤ b + 4 + Nat.clog 2 m / 2 := by
  by_cases he : m = 5
  · subst m
    have : Nat.clog 2 5 = 3 := by decide
    omega
  omega

/-- The interface bound for any cover by rectangles with `b` shared bits. -/
theorem RectangleCover.balanced_bits (hc : RectangleCover D f (BitString b))
    (hf : CycleSandwich f) (h : Balanced D) : m ≤ b + 4 + Nat.clog 2 m / 2 := by
  by_cases hm : 6 ≤ m
  · apply bits_of_choose_le_eight_mul_pow (by omega)
    simpa only [BitString, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
      hc.balanced_choose_le hf h hm
  exact small_order_bits (by omega)

/-- The same bound applies to an interface with at most `2^b` linear dimensions. -/
theorem Balanced.bits_of_rank_le (h : Balanced D) {K : Type*} [Field K]
    (hf : CycleSandwich f) (hr : (cutMatrix K D f).rank ≤ 2 ^ b) :
    m ≤ b + 4 + Nat.clog 2 m / 2 := by
  by_cases hm : 6 ≤ m
  · exact bits_of_choose_le_eight_mul_pow (by omega)
      ((h.choose_le_rank K hf hm).trans (Nat.mul_le_mul_left _ hr))
  exact small_order_bits (by omega)

end QGCT.BooleanSemantics
