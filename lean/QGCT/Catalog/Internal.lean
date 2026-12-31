module

public import QGCT.Catalog.Cost

/-!
# When the requested pool contains all the intermediates it needs

The full available pools form a union-closed family. A pool containing
the input projections is available in full precisely if every missing
part can be reached by gates staying inside the pool. Equivalently, its
price equals the elementary count of distinct noninput functions.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- The functions available after at most one gate over A. A function
already present can be repeated as both arguments of AND. -/
def Next (A : Pool m) (f : BooleanFunction m) : Prop :=
  ∃ o, ∃ v : Fin (signature.Arity o) → BooleanFunction m,
    (∀ i, v i ∈ A) ∧ applyGate o v = f

/-- Closure under exactly those gates whose result belongs to S. -/
structure ClosedInside (S A : Pool m) : Prop where
  input : inputs m ⊆ A
  step : ∀ {f}, f ∈ S → Next A f → f ∈ A

/-- Every intermediate can be chosen inside the given pool. -/
def Internal (S : Pool m) : Prop :=
  inputs m ⊆ S ∧ ∀ A, ClosedInside S A → S ⊆ A

variable {A B S : Pool m} {f g : BooleanFunction m}

theorem Next.mono (h : Next A f) (hab : A ⊆ B) : Next B f := by
  obtain ⟨o,v,hv,hf⟩ := h
  exact ⟨o,v,fun i => hab (hv i),hf⟩

theorem Next.not (h : f ∈ A) : Next A (fun x => !f x) :=
  ⟨.not,fun _ => f,fun _ => h,rfl⟩

theorem Next.and (hf : f ∈ A) (hg : g ∈ A) : Next A (fun x => f x && g x) :=
  ⟨.and,fun i => if i = 0 then f else g,fun _ => by dsimp only; split <;> assumption,rfl⟩

theorem Next.or (hf : f ∈ A) (hg : g ∈ A) : Next A (fun x => f x || g x) :=
  ⟨.or,fun i => if i = 0 then f else g,fun _ => by dsimp only; split <;> assumption,rfl⟩

theorem Next.old (hf : f ∈ A) : Next A f := by
  simpa using Next.and hf hf

theorem ClosedInside.restrict (h : ClosedInside S A) (hB : B ⊆ S) : ClosedInside B A :=
  ⟨h.input,fun hf hv => h.step (hB hf) hv⟩

theorem ClosedInside.program (h : ClosedInside S A) (p : Program signature m k)
    (hp : available interpretation p ⊆ S) : available interpretation p ⊆ A := by
  induction p with
  | empty =>
    rw [available_empty]
    exact h.input
  | @gate k p l ih =>
    rw [available_gate] at hp ⊢
    have hs := Set.insert_subset_iff.mp hp
    have ht := ih hs.2
    exact Set.insert_subset (h.step hs.1 ⟨l.op,_,fun i => ht ⟨l.wires i,rfl⟩,rfl⟩) ht

theorem Internal.available (p : Program signature m k) : Internal (available interpretation p) :=
  ⟨inputs_subset_available _,fun _ h => h.program p Set.Subset.rfl⟩

theorem Internal.union (h : Internal A) (h' : Internal B) : Internal (A ∪ B) :=
  ⟨h.1.trans Set.subset_union_left,fun U hu => Set.union_subset
    (h.2 U (hu.restrict Set.subset_union_left)) (h'.2 U (hu.restrict Set.subset_union_right))⟩

theorem Internal.cost (h : Internal S) : m + poolCost S = S.ncard := by
  let C := {A : Pool m | A ⊆ S ∧ inputs m ⊆ A ∧ m + poolCost A = A.ncard}
  have hn : C.Nonempty := ⟨inputs m,h.1,Set.Subset.rfl,by
    rw [inputs_card,show poolCost (inputs m) = 0 from (optimalPrice m).free,Nat.add_zero]⟩
  obtain ⟨A,⟨has,hi,hc⟩,hmax⟩ := C.toFinite.exists_maximal hn
  have he : ClosedInside S A := by
    refine ⟨hi,?_⟩
    rintro _ hf ⟨o,v,hv,rfl⟩
    by_cases hu : applyGate o v ∈ A
    · exact hu
    have hu' : insert (applyGate o v) A ∈ C := by
      refine ⟨Set.insert_subset hf has,hi.trans (Set.subset_insert _ _),
        le_antisymm ?_ (pool_card_le _)⟩
      rw [Set.ncard_insert_of_notMem hu,← hc,Nat.add_assoc]
      exact Nat.add_le_add_left ((optimalPrice m).step A o v hv) _
    exact hmax hu' (Set.subset_insert _ _) (Set.mem_insert _ _)
  rwa [Set.Subset.antisymm has (h.2 A he)] at hc

theorem internal_iff (S : Pool m) :
    Internal S ↔ m + poolCost S = S.ncard := by
  refine ⟨Internal.cost,fun h => ?_⟩
  obtain ⟨p,hp⟩ := poolCost_spec S
  have he := Set.eq_of_subset_of_ncard_le hp ((available_card_le p).trans h.le)
  rw [he]
  exact Internal.available _

theorem full_iff (S : Pool m) :
    Internal S ↔ ∃ k, ∃ p : Program signature m k, available interpretation p = S := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := poolCost_spec S
    exact ⟨_,p,(Set.eq_of_subset_of_ncard_le hp ((available_card_le p).trans h.cost.le)).symm⟩
  rintro ⟨_,p,rfl⟩
  exact Internal.available p

end QGCT.Catalog
