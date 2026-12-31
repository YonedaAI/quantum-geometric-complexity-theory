module

public import QGCT.Gap.TupleBundle

/-!
# Exact simultaneous cost of private enables

Every fresh bit can be pinned while the associated wire
remains nonconstant. All charged bits can be realized
simultaneously with one AND each.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Bundle

open PairTests.Isolation (Static nonstatic_values)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin d → BooleanFunction n} {π : Fin k → Fin d}
  {i j : Fin k} {l : Fin d}


theorem paid_feed (hv : ∀ i, ¬ Static (v i)) (π : Fin k → Fin d) :
    k ≤ (Cut.paid (feed n k) (Set.range (guard v π))).card := by
  have hh : Function.Injective (Fin.natAdd n : Fin k → Fin (n+k)) := by
    intro i j he
    have he' := congrArg Fin.val he
    change n+i.val = n+j.val at he'
    omega
  conv_lhs => rw [← Fintype.card_fin k,← card_univ,← card_image_of_injective _ hh]
  apply card_le_card
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact Cut.charge (fun h => h ⟨true,funext fun x => by simp [feed]⟩)
    (Set.mem_range_self _) (uses hv π i) (live hv π i)

def old (v : Fin d → BooleanFunction n) (k : ℕ) :=
  (fun f => f ∘ trim n k) '' Set.range v

theorem build (v : Fin d → BooleanFunction n) (π : Fin k → Fin d) (I : Finset (Fin k)) :
    Build (old v k) (guard v π '' (I : Set (Fin k)) ∪ old v k) I.card := by
  induction I using Finset.induction_on with
  | empty =>
    rw [coe_empty,Set.image_empty,Set.empty_union,card_empty]
    exact .refl _
  | @insert j I hj ih =>
    rw [coe_insert,Set.image_insert_eq,Set.insert_union,card_insert_of_notMem hj]
    apply ih.thenBuild
    exact build_and (Or.inr ⟨Fin.natAdd n j,rfl⟩)
      (Or.inl (Or.inr ⟨_,Set.mem_range_self (π j),rfl⟩))

theorem build_all (v : Fin d → BooleanFunction n) (π : Fin k → Fin d) :
    Build (old v k) (Set.range (guard v π)) k := by
  have hh := build v π univ
  rw [card_univ,Fintype.card_fin,coe_univ,Set.image_univ] at hh
  exact hh.keep Set.subset_union_left

theorem shift (hv : ∀ i, ¬ Static (v i)) (hπ : Function.Surjective π) :
    Cut.Shift (Set.range v) (Set.range (guard v π)) k := by
  apply Cut.extension (φ:=trim n k) (simple n k) _ (paid_feed hv π) (build_all v π)
  · unfold trim
    rw [Cut.free_inputs (projections (Fin.castAdd k)),zero_add]
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := hπ i
  exact ⟨_,Set.mem_range_self j,live hv π j,pull _ _ _⟩

end Bundle

end QGCT.Gap.Tuple