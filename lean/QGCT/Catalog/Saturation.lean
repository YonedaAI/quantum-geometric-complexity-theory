module

public import QGCT.Catalog.Cost
public import Cslib.Computability.Circuit.Normalization

/-!
# All maximal available pools have the same cardinality

If one gate can still be afforded at a maximal pool then the pool is closed
under those operations. Boolean completeness makes it the full universe.
Before saturation every maximal pool has exactly `m + r` functions and
admits a presentation by `r` pairwise distinct gate functions.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

theorem Peak.inputs_subset (P : Peak m r) : inputs m ⊆ P.val := by
  obtain ⟨i,h⟩ := P.address
  rw [← h]
  exact inputs_subset_available _

theorem Peak.closed (P : Peak m r) (h : poolCost P.val < r) (p : Program signature m k) :
    available interpretation p ⊆ P.val := by
  induction p with
  | empty =>
    rw [available_empty]
    exact P.inputs_subset
  | @gate k p l ih =>
    let v := fun i => p.wireFunction interpretation (l.wires i)
    have hv : ∀ i, v i ∈ P.val := fun i => ih ⟨l.wires i,rfl⟩
    have hs := P.eq (((optimalPrice m).step _ l.op v hv).trans h) (Set.subset_insert _ _)
    rw [available_gate]
    exact Set.insert_subset (hs.symm ▸ Set.mem_insert _ _) ih

theorem Peak.saturated (P : Peak m r) (h : poolCost P.val < r) : P.val = Set.univ := by
  obtain ⟨p,hp⟩ := poolCost_spec (Set.univ : Pool m)
  exact Set.eq_univ_of_univ_subset (hp.trans (P.closed h p))

theorem Peak.price (P : Peak m r) :
    poolCost P.val = min r (poolCost (Set.univ : Pool m)) := by
  have hu : poolCost P.val ≤ poolCost (Set.univ : Pool m) :=
    (optimalPrice m).mono (Set.subset_univ _)
  rcases P.cost.eq_or_lt with h | h
  · omega
  rw [P.saturated h] at *
  exact (min_eq_right h.le).symm

theorem Peak.card (P : Peak m r) : P.val.ncard = min (m + r) (2 ^ (2 ^ m)) := by
  have hv : m + poolCost P.val = P.val.ncard := by
    obtain ⟨i,hi⟩ := P.address
    rw [← hi]
    exact available_cost _
  rw [← hv, P.price, ← Nat.add_min_add_left, universe_cost]

theorem Peak.program (P : Peak m r) (h : m + r ≤ 2 ^ (2 ^ m)) :
    ∃ p : Program signature m r, available interpretation p = P.val ∧
      p.Irredundant interpretation := by
  obtain ⟨i,hi⟩ := P.address
  have hb := (decode m r i).bound
  obtain ⟨k,hk,p,ρ,hρ,hir⟩ := (decode m r i).program.exists_irredundant interpretation
  have hp : P.val ⊆ available interpretation p := by
    rw [← hi]
    rintro _ ⟨w,rfl⟩
    exact ⟨ρ w, funext fun x => hρ x w⟩
  have he := P.eq ((poolCost_le p (Set.Subset.refl _)).trans (hk.trans hb)) hp
  have hc := available_card_le p
  rw [← he, P.card, min_eq_left h] at hc
  obtain rfl : k = r := by omega
  exact ⟨p, he.symm, hir⟩

theorem Peak.of_full {S : Pool m} (h : poolCost S ≤ r) (hs : S.ncard = m + r) :
    ∃ P : Peak m r, P.val = S := by
  obtain ⟨P,hp⟩ := (peaks_exact _ _ S).mp h
  have hc := Peak.card P
  exact ⟨P,(Set.eq_of_subset_of_ncard_le hp (by rw [hc,hs]; exact min_le_left _ _)).symm⟩

theorem width_zero (h : 2 ^ (2 ^ m) ≤ m + r) : width m r = 0 := by
  let T := fun _ : Fin (2 ^ 0) => (Set.univ : Pool m)
  have hu := universe_cost m
  refine Nat.eq_zero_of_le_zero (Exact.width_le (A := T) ?_)
  intro S
  exact ⟨fun _ => ⟨0, Set.subset_univ _⟩, fun _ =>
    show poolCost S ≤ r from ((optimalPrice m).mono (Set.subset_univ S)).trans
      (show poolCost (Set.univ : Pool m) ≤ r from by omega)⟩

end QGCT.Catalog
