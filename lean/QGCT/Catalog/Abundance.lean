module

public import QGCT.Catalog.Unused
public import QGCT.Catalog.Mass

/-!
# Almost all address bits are necessary at full gate range

The forced pool of indicators and two-row masks costs linearly many bits
in the number of truth-table rows. Each truth table has enough constant
two-row masks outside any three excluded blocks to meet the simultaneous
hitting estimate.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Moves

variable {Q : Family m} {B A S : Pool m} {D E : Set (BitString m)}
  {f g u v : BooleanFunction m}

variable {l : ℕ}

theorem rich_pairs (e : Rows m l) (hl : 0 < l) :
    Rich (masks e) (Fintype.card (PairIndex l)) := by
  intro f D E F hu hv hw
  obtain ⟨s,hs⟩ := unused e hl hu hv hw
  choose q b hq using fun t => common (fun j => f (e (t,j)))
  let T := (Fintype.equivFin (PairIndex l)).symm
  refine ⟨T.toEmbedding.trans ⟨_,change_injective e s q⟩,?_⟩
  intro i
  change change e s q (T i) ∈ masks e ∧ Flat f (change e s q (T i)) ∧
    Disjoint (D ∪ E ∪ F) (change e s q (T i))
  generalize T i = p
  rcases p with ⟨t,i,j⟩
  refine ⟨⟨some (s t,q (s t) (Fin.castAdd 256 i),q (s t) (Fin.natAdd 256 j)),rfl⟩,
    ⟨b (s t),?_⟩,Set.disjoint_left.mpr ?_⟩
  · rintro _ (rfl|h)
    · exact hq _ _
    rw [Set.mem_singleton_iff.mp h]
    exact hq _ _
  rintro _ h (rfl|he)
  · exact hs t _ h
  rw [Set.mem_singleton_iff.mp he] at h
  exact hs t _ h

theorem enough_pairs (e : Rows m l) (hl : 16 ≤ l) :
    12 * (4*2^m+1) ≤ Fintype.card (PairIndex l) := by
  rw [← row_count e]
  simp only [PairIndex,Fintype.card_prod,Fintype.card_fin]
  omega

theorem rows_exist (hm : 14 ≤ m) : ∃ l, 16 ≤ l ∧ Nonempty (Rows m l) := by
  refine ⟨2^(m-10),Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ m-10 by omega),
    ⟨Fintype.equivOfCardEq ?_⟩⟩
  simp only [Fintype.card_prod,Fintype.card_fin,BitString,Fintype.card_fun,Fintype.card_bool]
  rw [show 1024 = 2^10 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 10 ≤ m)]

theorem many_full (hm : 14 ≤ m) :
    2^(2^(2^m)) ≤ Fintype.card (State m) * 2^(2053 * 2^m) := by
  have ht : m + 3 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      rw [Nat.pow_succ]
      omega
  obtain ⟨l,hl,⟨e⟩⟩ := rows_exist hm
  obtain ⟨B,hi,hb,hc⟩ := sources e
  have hu := state_lower (rich_pairs e (by omega)) (enough_pairs e hl)
    (empty_mem e) (singleton_mem e) hi hb
  rw [Nat.mul_comm 2 _, Nat.mul_assoc, ← Nat.pow_succ] at hu
  refine hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))
  omega

end Moves

/-- Let N be the number of Boolean functions. Any exact menu supporting
the full gate range requires at least N − 2054 log₂ N binary positions. -/
theorem global_log {R : ℕ} (hm : 14 ≤ m) (hr : 2^(2^m)-m ≤ R) :
    2^(2^m) ≤ menuWidth m R + 2054 * 2^m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine (Moves.many_full hm).trans ((Nat.mul_le_mul_right _ (state_upper (by omega) hr)).trans ?_)
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

end QGCT.Catalog
