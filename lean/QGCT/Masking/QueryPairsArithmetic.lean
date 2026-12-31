module

public import QGCT.Masking.QueryPairsDefect

/-!
# The exact first raw price defect for two return cycles

For odd return and two cycles, the first order of strict real price
loss, or of contextual whole-bit price loss, is exactly n. A single
additional positive row keeps the matrix at full rank for every
order whose sparse indicators are present.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField QGCT.Moments QGCT.TensorPricing QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram Leading

variable {n q : ℕ} {F : Finset (BooleanFunction n)}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (P : Place K)
    {X : Type*} [PseudoMetricSpace X] {a b : X}

theorem defect_iff (hn : 0 < n) (hf : Covers F (n-1)) (q : ℕ) :
    (Witness.gram (power n 2 q) F).rank < #(masks n q) ↔ n ≤ q := by
  refine ⟨fun hd => le_of_not_gt fun hq => ?_,fun hq => defect hn hq F⟩
  exact hd.ne (full hq (ordinary_available n) (power_realized n 2 q) (by decide)
    (fun S hS => hf S (hS.trans (by omega))))

theorem raw_two (ho : Odd (degree P / Nat.gcd H.index (degree P)))
    (hg : Nat.gcd H.index (degree P) = 2) (n q : ℕ) :
    raw h s P (@translates n) q = power n 2 q := by
  rw [ordinary]
  funext f U
  rw [Recovery.localData_eq _ _ ho,hg,power]

theorem local_defect (ho : Odd (degree P / Nat.gcd H.index (degree P)))
    (hg : Nat.gcd H.index (degree P) = 2) (hn : 0 < n) (hf : Covers F (n-1)) (q : ℕ) :
    (Witness.gram (raw h s P (@translates n) q) F).rank < #(masks n q) ↔ n ≤ q := by
  rw [raw_two h s P ho hg]
  exact defect_iff hn hf q

theorem raw_prices (ho : Odd (degree P / Nat.gcd H.index (degree P)))
    (hg : Nat.gcd H.index (degree P) = 2) (hn : 0 < n) (hf : Covers F (n-1))
    (hab : 0 < dist a b) (q : ℕ) :
    let M := Witness.gram (raw h s P (@translates n) q) F
    let I := (1 : Matrix (masks n q) (masks n q) ℂ)
    (sInf (networkPrices a b M) < dist a b * bits #(masks n q) ↔ n ≤ q) ∧
    ((∃ j ∈ Context.fullMenu #(masks n q),
      Context.reading a b M j + dist a b ≤ Context.reading a b I j) ↔ n ≤ q) := by
  let M := Witness.gram (raw h s P (@translates n) q) F
  let I := (1 : Matrix (masks n q) (masks n q) ℂ)
  have he : I.rank = #(masks n q) := by simp [I]
  have hh := local_defect h s P ho hg hn hf q
  dsimp only
  constructor
  · rw [(optimal_networkPrice ..).csInf_eq,twoSitePrice,mul_lt_mul_iff_right₀ hab]
    constructor
    · intro hu
      apply hh.mp
      exact lt_of_not_ge fun h' => hu.not_ge (bits_mono
        (card_pos.mpr ⟨∅,by simp [masks]⟩) h')
    intro hq
    rcases Nat.eq_zero_or_pos M.rank with hz|hz
    · have hl : 1 < #(masks n q) :=
        (show 1 < 2^1 by decide).trans_le (Entropy.short_masks
          (by have := Nat.lt_two_pow_self (n := n); omega) (by omega))
      change bits M.rank < _
      rw [hz,show bits 0 = 0 by simp [bits]]
      exact bits_pos hl
    exact bits_strict hz (hh.mpr hq)
  rw [← Context.full_rank_iff hab he.le,he]
  exact hh

theorem padded_full (ho : Odd (degree P / Nat.gcd H.index (degree P))) (hf : Covers F q) :
    (Witness.gram (raw h s P (@padded n) q) F).rank = #(masks n q) :=
  full_of_contains (padded_contains (Nat.gcd_pos_of_pos_right _ (degree_pos P)))
    (odd_return h s P _ ho q) hf

end Coherent.Pairs

end QGCT.Masking
