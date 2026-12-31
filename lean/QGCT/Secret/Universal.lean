module

public import QGCT.Secret.Cover
public import Mathlib.Data.Fintype.Powerset

/-!
# One finite source shape for every monotone access predicate

Use all unqualified sets as the blocking family. The local
indices for participant i embed in the subsets of the
remaining coordinates. This construction includes the empty
ground set and the identically false predicate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


abbrev Forbidden (M : Set α → Prop) := {S : Set α // ¬ M S}

def forbidden (M : Set α → Prop) (t : Forbidden M) := t.val

variable {M : Set α → Prop}

theorem forbidden_cover (hm : Monotone M) : Cover M (forbidden M) := by
  intro S
  exact ⟨fun hs => ⟨⟨S,hs⟩,Set.Subset.rfl⟩,
    fun ⟨t,ht⟩ hs => t.property (hm ht hs)⟩

def others (i : α) (T : Set α) : Set {a : α // a ≠ i} := Subtype.val ⁻¹' T

theorem others_reflect {i : α} {S T : Set α} (hs : i ∉ S) (ho : others i S ⊆ others i T) :
    S ⊆ T := by
  intro a ha
  have h : a ≠ i := fun h => hs (h ▸ ha)
  exact ho (show (⟨a,h⟩ : {a : α // a ≠ i}) ∈ others i S from ha)

theorem local_injective (M : Set α → Prop) (i : α) :
    Function.Injective (fun t : Cover.Reads (forbidden M) i => others i t.val.val) := by
  intro u v h
  exact Subtype.ext (Subtype.ext (Set.Subset.antisymm
    (others_reflect u.property h.le) (others_reflect v.property h.ge)))

variable [Fintype α] [DecidableEq α]

theorem exponential (hm : Monotone M) (he : ¬ M ∅) :
    Nonempty (Scheme M (2^Fintype.card α) (2^(Fintype.card α - 1))) := by
  apply (forbidden_cover hm).exists_scheme he
  · rw [← Fintype.card_set]
    exact Fintype.card_subtype_le _
  intro i
  apply (Fintype.card_le_of_injective _ (local_injective M i)).trans
  rw [Fintype.card_set,Fintype.card_subtype_compl (p:=fun a => a = i),
    Fintype.card_subtype_eq]

theorem universal {α : Type*} [Fintype α] [DecidableEq α] :
    ∃ n j : ℕ, ∀ M : Set α → Prop, Monotone M → ¬ M ∅ → Nonempty (Scheme M n j) :=
  ⟨_,_,fun _ hm he => exponential hm he⟩

end QGCT.Secret