module

public import QGCT.Quantum.BridgeDevice

/-!
# Keeping the address supply separate from the dormant data

The construction requires a fresh address after any bounded number
of vertices has been used. It never needs an address incident with
the dormant square. A matching outside that square suffices.
-/

@[expose] public section

noncomputable section

open Finset Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Bridge

variable {m k r : ℕ} {Y B : Finset (Fin m)} {L : Finset (Fin (m*m))}

structure Room (Y : Finset (Fin m)) (L : Finset (Fin (m*m))) (k : ℕ) : Prop where
  space : 2*Y.card+k ≤ m
  fresh : ∀ D : Finset (Fin m), D.card ≤ k →
    ∃ a b : Fin m, a ∉ D ∪ Y ∧ b ∉ D ∪ Y ∧ a ≠ b ∧ edge a b ∈ L

lemma Room.mono (h : Room Y L k) (hb : B ⊆ Y) (hr : r ≤ k) : Room B L r := by
  refine ⟨(Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card hb)) hr).trans h.space,?_⟩
  intro D hd
  obtain ⟨a,b,ha,hb',e,he⟩ := h.fresh D (hd.trans hr)
  have hs : D ∪ B ⊆ D ∪ Y := union_subset_union (Subset.refl _) hb
  exact ⟨a,b,fun h => ha (hs h),fun h => hb' (hs h),e,he⟩

lemma Room.of_count (hl : L ⊆ arcInputs m)
    (hc : 2*(Y.card+k)*m < L.card) : Room Y L k := by
  have hu : L.card ≤ m*m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hm := lt_of_mul_lt_mul_right (hc.trans_le hu) (Nat.zero_le _)
  refine ⟨by omega,?_⟩
  intro D hd
  have := card_union_le D Y
  exact Access.fresh_arc hl ((Nat.mul_le_mul_right m (by omega)).trans_lt hc)

end QGCT.Quantum.Bridge
