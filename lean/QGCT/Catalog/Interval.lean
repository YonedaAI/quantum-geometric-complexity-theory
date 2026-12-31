module

public import QGCT.Catalog.Internal

/-!
# Intervals of full available pools

Every extension of a base pool is available in full if and only if the
base is available and each Boolean function can be obtained from it by
one additional gate. Counting the syntax of that gate gives a universal
lower bound on the base size.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- The entire inclusion interval above B consists of available pools. -/
def FullInterval (B : Pool m) := ∀ S : Pool m, B ⊆ S → Internal S

variable {B : Pool m}

theorem Internal.insert_iff (h : Internal B) (f : BooleanFunction m) :
    Internal (insert f B) ↔ Next B f := by
  constructor
  · intro hh
    by_contra hn
    have hc : ClosedInside (insert f B) B := by
      refine ⟨h.1,?_⟩
      intro g hg ho
      rcases Set.mem_insert_iff.mp hg with rfl|hg
      · exact False.elim (hn ho)
      exact hg
    exact hn (Next.old (hh.2 B hc (Set.mem_insert _ _)))
  intro hn
  refine ⟨h.1.trans (Set.subset_insert _ _),fun S hs => ?_⟩
  have hb := h.2 S (hs.restrict (Set.subset_insert f B))
  exact Set.insert_subset (hs.step (Set.mem_insert _ _) (hn.mono hb)) hb

theorem interval_iff (B : Pool m) : FullInterval B ↔ Internal B ∧ ∀ f, Next B f := by
  constructor
  · intro h
    have hb := h B Set.Subset.rfl
    exact ⟨hb,fun f => (hb.insert_iff f).mp (h _ (Set.subset_insert _ _))⟩
  rintro ⟨hb,h⟩ S hs
  refine ⟨hb.1.trans hs,fun A ha => ?_⟩
  have hba := hb.2 A (ha.restrict hs)
  exact fun f hf => ha.step hf ((h f).mono hba)

theorem FullInterval.cost (h : FullInterval B) {S : Pool m} (hs : B ⊆ S) :
    m + poolCost S = S.ncard := (h S hs).cost

theorem FullInterval.size_lower (h : FullInterval B) :
    2 ^ (2 ^ m) ≤ letters B.ncard 0 := by
  let E : Wire B.ncard 0 ≃ B := (wireCode _ _).trans
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,Nat.add_zero]))
  let read (l : Line signature B.ncard 0) : BooleanFunction m :=
    applyGate l.op (fun i => (E (l.wires i)).val)
  have hu : Function.Surjective (read ∘ (lineCode B.ncard 0).symm) := by
    intro f
    obtain ⟨o,v,hv,rfl⟩ := (interval_iff B).mp h |>.2 f
    let l : Line signature B.ncard 0 := ⟨o,fun i => E.symm ⟨v i,hv i⟩⟩
    refine ⟨lineCode _ _ l,?_⟩
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    simp [read,l]
  simpa [BooleanFunction,BitString,Fintype.card_fun] using Fintype.card_le_of_surjective _ hu

end QGCT.Catalog
