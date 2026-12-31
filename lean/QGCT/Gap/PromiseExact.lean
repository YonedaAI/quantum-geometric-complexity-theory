module

public import QGCT.Gap.PromiseInversion

/-!
# One mask bit at a sharp Markov threshold

Suppose a nonconstant old problem admits a circuit
attaining the two separate minima, with no constant
gates, and its maximum decrease plus one is a power
of two. After at least one disjunction the terminal
value is true. A fresh mask then forces one new NOT.
The sparse table certifies the full gate spectrum.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics
variable {S : Finset (BitString n)} {x : BitString n} {F : Wire (n+7*m+r)}
  {p : Program signature (n+7*m+r) k} {α β : ℝ}
local notation "oneWire" => Cslib.Circuits.single
variable {H : Wire (n+7*(m+1)+1)} {d b t : ℕ}

structure Sharp (f : Wire n) : Prop where
  varies : ¬Static f
  efficient : poolCost {f} = binarySize f + minimumNot f
  threshold : decrease (oneWire f) + 1 = 2^minimumNot f

theorem Sharp.of_binary (hf : ¬Static f) (he : poolCost {f} = binarySize f) : Sharp f := by
  have hh := split_lower f
  have hn : minimumNot f = 0 := by omega
  have hm := static_rank hn
  have hd : decrease (oneWire f) = 0 :=
    (decrease_eq_zero_iff _).mpr (fun _ _ h _ => hm h)
  exact ⟨hf,by rw [he,hn,add_zero],by rw [hd,hn]; rfl⟩

theorem Sharp.raise (h : Sharp f) (m : ℕ) :
    minimumNot (hard f (m+1) 1) = minimumNot f + 1 := by
  rw [hard_minimum]
  have hh := h.threshold
  have he : (1+1)/2 = (1:ℕ) := by decide
  rw [he]
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < (2:ℕ))).mpr (by omega)

theorem Sharp.cost (h : Sharp f) (m : ℕ) :
    poolCost {hard f (m+1) 1} = poolCost {f} + 11*(m+1) + 4 := by
  obtain ⟨_,hu,hb⟩ := hard_cost h.varies (m+1) 1
  have hd := split_lower (hard f (m+1) 1)
  rw [hb,h.raise] at hd
  have := h.efficient
  omega

theorem Sharp.both (h : Sharp f) (m : ℕ) :
    poolCost {hard f (m+1) 1} = binarySize (hard f (m+1) 1) + minimumNot (hard f (m+1) 1) := by
  rw [h.cost,h.raise,(hard_cost h.varies _ _).2.2,h.efficient]
  omega

theorem counts_iff (hf : ¬Static f) (he : poolCost {f} = binarySize f + minimumNot f) :
    GateCounts f k b t ↔ binarySize f ≤ b ∧ minimumNot f ≤ t ∧ b+t ≤ k := by
  constructor
  · rintro ⟨q,hq,rfl,rfl⟩
    exact ⟨binary_le hq,lower_not hq,q.cost_binaryCost_add_notCost.le.trans
      q.cost_nonconstantCost_le⟩
  rintro ⟨hb,ht,hk⟩
  obtain ⟨q,hq⟩ := poolCost_spec ({f} : Pool n)
  have hu := binary_le (hq (Set.mem_singleton _))
  have hv := lower_not (hq (Set.mem_singleton _))
  have hh := q.cost_binaryCost_add_notCost.le.trans q.cost_nonconstantCost_le
  exact (GateCounts.iff_resources hf k b t).mpr
    ⟨⟨_,q,hq,by omega,by omega,by omega⟩,hk⟩

theorem Sharp.counts (h : Sharp f) (m k b t : ℕ) :
    GateCounts (hard f (m+1) 1) k b t ↔
      binarySize f + 11*(m+1) + 3 ≤ b ∧ minimumNot f + 1 ≤ t ∧ b+t ≤ k := by
  rw [counts_iff (show ¬Static (hard f (m+1) 1) from Xor.live _) (h.both m),h.raise,(hard_cost h.varies _ _).2.2,mul_one]

theorem Sharp.minimum (h : Sharp f) (hh : ∀ x ∈ sparseSet f (m+1) 1,
    H x = hard f (m+1) 1 x) :
    poolCost {f} + 11*(m+1) + 4 ≤ poolCost {H} := by
  rw [← h.cost,h.both]
  exact (Nat.add_le_add (sparse_binary h.varies hh) (sparse_minimum hh)).trans (split_lower H)

theorem Sharp.dominates (h : Sharp f) (hh : ∀ x ∈ sparseSet f (m+1) 1,
    H x = hard f (m+1) 1 x) (hc : GateCounts H k b t) :
    GateCounts (hard f (m+1) 1) k b t := by
  obtain ⟨q,hq,rfl,rfl⟩ := hc
  exact (counts_iff (show ¬Static (hard f (m+1) 1) from Xor.live _) (h.both m)).mpr
    ⟨(sparse_binary h.varies hh).trans (binary_le hq),
      (sparse_minimum hh).trans (lower_not hq),
      q.cost_binaryCost_add_notCost.le.trans q.cost_nonconstantCost_le⟩

theorem efficient_weight (hf : ¬Static f)
    (he : poolCost {f} = binarySize f + minimumNot f) (ha : 0 ≤ α) (hb : 0 ≤ β) :
    weighted α β f = α * binarySize f + β * minimumNot f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨q,hq,hc,hd⟩ := (counts_iff (k:=poolCost {f}) hf he).mpr
      ⟨le_rfl,le_rfl,he.ge⟩
    have hh := weighted_le ha hb hq
    rwa [amount,hc,hd] at hh
  apply le_weighted
  intro k p hp
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (binary_le hp)) ha)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lower_not hp)) hb)

theorem Sharp.weight (h : Sharp f) (m : ℕ) (ha : 0 ≤ α) (hb : 0 ≤ β) :
    weighted α β (hard f (m+1) 1) =
      weighted α β f + (11*((m:ℝ)+1)+3)*α + β := by
  rw [efficient_weight (show ¬Static (hard f (m+1) 1) from Xor.live _) (h.both m) ha hb,
    efficient_weight h.varies h.efficient ha hb,(hard_cost h.varies _ _).2.2,h.raise]
  push_cast
  ring

theorem Sharp.weight_minimal (h : Sharp f)
    (hh : ∀ x ∈ sparseSet f (m+1) 1, H x = hard f (m+1) 1 x)
    (ha : 0 ≤ α) (hb : 0 ≤ β) :
    weighted α β (hard f (m+1) 1) ≤ weighted α β H := by
  apply le_weighted
  intro k p hp
  obtain ⟨q,hq,hc,hd⟩ := h.dominates hh (show GateCounts H k (p.cost bcost) (p.cost notCost)
    from ⟨p,hp,rfl,rfl⟩)
  have hu := weighted_le ha hb hq
  rwa [amount,hc,hd] at hu

end QGCT.Gap.PairTests.Isolation.Promise
