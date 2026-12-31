module

public import QGCT.Catalog.Cover
public import QGCT.Routing.Contact

/-!
# Enumerating candidate output wires without truth-table preprocessing
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

open Cslib.Circuits Cslib.Circuits.Boolean
variable {m r : ℕ}

abbrev Choice (m r : ℕ) :=
  Σ i : Fin (2^Catalog.bits m r), Wire m (Catalog.decode m r i).size

def value (a : Choice m r) : BooleanFunction m :=
  fun x => (Catalog.decode m r a.1).program.trace interpretation x a.2

theorem accessible (r : ℕ) (f : BooleanFunction m) :
    (∃ a : Choice m r, value a = f) ↔ complexity interpretation (single f) ≤ r := by
  have he : poolCost {f} = complexity interpretation (single f) := optimalPrice_singleton f
  rw [← he,Catalog.cover_iff]
  constructor
  · rintro ⟨⟨i,w⟩,ha⟩
    exact ⟨i,Set.singleton_subset_iff.mpr (mem_available.mpr ⟨w,congrFun ha⟩)⟩
  rintro ⟨i,hi⟩
  obtain ⟨w,hw⟩ := mem_available.mp (Set.singleton_subset_iff.mp hi)
  exact ⟨⟨i,w⟩,funext hw⟩

theorem choice_card (m r : ℕ) :
    Fintype.card (Choice m r) ≤ 2^Catalog.bits m r * (m + r) := by
  unfold Choice
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (2^Catalog.bits m r), (m + r) := by
        refine sum_le_sum fun i _ => ?_
        rw [Wire.card]
        exact Nat.add_le_add_left (Catalog.decode m r i).bound m
    _ = _ := by simp
end QGCT.Routing
