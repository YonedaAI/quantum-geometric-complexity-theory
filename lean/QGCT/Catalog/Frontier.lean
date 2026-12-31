module

public import QGCT.Catalog.Cover
public import Mathlib.Data.Set.Card

/-!
# The smallest exact catalog of available pools

Addressing every syntactic program requires `bits m r` bits. Once equal
pools and strict subpools may share an address, exactly the inclusion-maximal
available pools are forced. They are defined from the syntax decoder alone.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- Any family recognizing exactly the pools achievable within budget. -/
def Exact {ι : Type*} (m r : ℕ) (T : ι → Pool m) :=
  ∀ S, poolCost S ≤ r ↔ ∃ i, S ⊆ T i

/-- Maximal entries of the program catalog, without repeated values. -/
abbrev Peak (m r : ℕ) :=
  {P : Pool m // Maximal (fun S => S ∈ Set.range (covers m r)) P}

def width (m r : ℕ) := Nat.clog 2 (Fintype.card (Peak m r))

theorem Peak.address (P : Peak m r) : ∃ i, covers m r i = P.val :=
  P.property.1

theorem Peak.cost (P : Peak m r) : poolCost P.val ≤ r := by
  obtain ⟨i,h⟩ := P.address
  rw [← h]
  exact covers_cost _ _ _

theorem Peak.eq (P : Peak m r) {S : Pool m} (hs : poolCost S ≤ r) (h : P.val ⊆ S) :
    P.val = S := by
  obtain ⟨i,hi⟩ := (cover_iff _ _ S).mp hs
  exact Set.Subset.antisymm h (hi.trans (P.property.2 ⟨i,rfl⟩ (h.trans hi)))

theorem peaks_exact (m r : ℕ) : Exact m r (@Subtype.val _ _ : Peak m r → Pool m) := by
  intro S
  constructor
  · intro hs
    obtain ⟨i,hi⟩ := (cover_iff _ _ S).mp hs
    let A := {U : Pool m | U ∈ Set.range (covers m r) ∧ S ⊆ U}
    have hn : A.Nonempty := ⟨_, ⟨i,rfl⟩, hi⟩
    obtain ⟨P,⟨hp,hsp⟩,hmax⟩ := A.toFinite.exists_maximal hn
    exact ⟨⟨P,hp,fun _ hu hpu => hmax ⟨hu,hsp.trans hpu⟩ hpu⟩, hsp⟩
  · rintro ⟨P,h⟩
    exact ((optimalPrice m).mono h).trans (Peak.cost P)

variable {ι : Type*} {T : ι → Pool m}

theorem Exact.forced (h : Exact m r T) (P : Peak m r) : ∃ i, T i = P.val := by
  obtain ⟨i,hi⟩ := (h P.val).mp P.cost
  exact ⟨i,(P.eq ((h (T i)).mpr ⟨i, Set.Subset.rfl⟩) hi).symm⟩

theorem Exact.card_le [Fintype ι] (h : Exact m r T) :
    Fintype.card (Peak m r) ≤ Fintype.card ι := by
  choose f hf using h.forced
  refine Fintype.card_le_of_injective f ?_
  exact fun P Q he => Subtype.ext ((hf P).symm.trans ((congrArg T he).trans (hf Q)))

theorem Exact.width_le {b : ℕ} {A : Fin (2 ^ b) → Pool m} (h : Exact m r A) :
    width m r ≤ b :=
  Nat.clog_le_of_le_pow (by simpa using h.card_le)

theorem width_le (m r : ℕ) : width m r ≤ bits m r :=
  Exact.width_le (r := r) (A := covers m r) (cover_iff m r)

theorem peak_nonempty (m r : ℕ) : Nonempty (Peak m r) := by
  obtain ⟨P,_⟩ := (peaks_exact m r (covers m r (encode ⟨0, Nat.zero_le _, .empty⟩))).mp
    (covers_cost _ _ _)
  exact ⟨P⟩

/-- A single address for each maximal pool, with padding at all other indices. -/
def compact (m r : ℕ) (i : Fin (2 ^ width m r)) : Pool m :=
  if h : i.val < Fintype.card (Peak m r) then
    ((Fintype.equivFin (Peak m r)).symm ⟨i.val,h⟩).val
  else (Classical.choice (peak_nonempty m r)).val

theorem compact_exact (m r : ℕ) : Exact m r (compact m r) := by
  intro S
  rw [peaks_exact m r S]
  constructor
  · rintro ⟨P,hp⟩
    let i := Fintype.equivFin (Peak m r) P
    refine ⟨i.castLE (Nat.le_pow_clog (by decide) _), ?_⟩
    unfold compact
    split
    · change S ⊆ ((Fintype.equivFin (Peak m r)).symm i).val
      simpa [i] using hp
    rename_i hn
    exact False.elim (hn i.isLt)
  rintro ⟨i,hi⟩
  unfold compact at hi
  split at hi <;> exact ⟨_,hi⟩

end QGCT.Catalog
