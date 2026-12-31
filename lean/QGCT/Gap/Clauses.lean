module

public import QGCT.Gap.Gates
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Count

/-!
# Triple disjunctions and covers by pairs

A pair may be used with arbitrary multiplicity. For a batch of size
`N`, the covering constraint asks for at least `N` occurrences contained
in each requested triple. Occurrences are counted as a multiset.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

abbrev Pair (n : ℕ) := {D : Finset (Fin n) // D.card = 2}
abbrev Triple (n : ℕ) := {T : Finset (Fin n) // T.card = 3}
abbrev Family (n : ℕ) := Finset (Triple n)
abbrev Pairs (n : ℕ) := Multiset (Pair n)
abbrev Config (n : ℕ) := Multiset (Pool n)

variable {n N : ℕ} {D : Pair n} {T U : Triple n} {F : Family n} {S : Pool n}

def clause (s : Finset (Fin n)) : BooleanFunction n :=
  fun x => decide (∃ i ∈ s, x i = true)

def helper (D : Pair n) := clause D.val
def target (T : Triple n) := clause T.val

def outputs (F : Family n) : Pool n := {f | ∃ T ∈ F, target T = f}

def Hit (T : Triple n) (D : Pair n) : Prop := D.val ⊆ T.val

def multiplicity (T : Triple n) (u : Pairs n) := u.countP (Hit T)

def Covers (F : Family n) (N : ℕ) (u : Pairs n) : Prop :=
  ∀ T ∈ F, N ≤ multiplicity T u

theorem mem_outputs (h : T ∈ F) : target T ∈ outputs F := ⟨T,h,rfl⟩

theorem Hit.extra (h : Hit T D) : ∃ i, T.val = insert i D.val := by
  obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show D.val.card < T.val.card by rw [D.property,T.property]; decide)
  refine ⟨i,(eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,h⟩) ?_).symm⟩
  rw [card_insert_of_notMem hne,D.property,T.property]

theorem clause_pair {i j : Fin n} :
    clause {i,j} = joinBit (fun x => x i) (fun x => x j) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [clause, joinBit]

theorem Hit.target_join (h : Hit T D) : ∃ i, target T = joinBit (fun x => x i) (helper D) := by
  obtain ⟨i,hi⟩ := h.extra
  refine ⟨i,?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [target,hi,joinBit,clause,helper]

theorem helper_build (S : Pool n) (D : Pair n) : Build S (insert (helper D) S) 1 := by
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp D.property
  rw [helper,he,clause_pair]
  exact build_or (Or.inr ⟨i,rfl⟩) (Or.inr ⟨j,rfl⟩)

theorem target_build (h : Hit T D) (hs : helper D ∈ S) : Build S (insert (target T) S) 1 := by
  obtain ⟨i,he⟩ := h.target_join
  rw [he]
  exact build_or (Or.inr ⟨i,rfl⟩) (Or.inl hs)

theorem gather (hs : helper D ∈ S) (h : ∀ T ∈ F, Hit T D) :
    ∃ U, Build S U F.card ∧ S ⊆ U ∧ ∀ T ∈ F, target T ∈ U := by
  induction F using Finset.induction_on with
  | empty => exact ⟨S,Run.refl _,Set.Subset.rfl,by simp⟩
  | @insert T F ht ih =>
    have ht' := h T (mem_insert_self _ _)
    obtain ⟨U,hu,hk,hv⟩ := ih (fun V hv => h V (mem_insert_of_mem hv))
    rw [card_insert_of_notMem ht]
    refine ⟨_, hu.thenBuild (target_build ht' (hk hs)), hk.trans (Set.subset_insert _ _), ?_⟩
    intro V hw
    rcases mem_insert.mp hw with rfl | hw
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hv V hw)

theorem gather_from (S : Pool n) (D : Pair n) (h : ∀ T ∈ F, Hit T D) :
    ∃ U, Build S U (1 + F.card) ∧ S ⊆ U ∧ ∀ T ∈ F, target T ∈ U := by
  obtain ⟨U,hu,hk,hv⟩ := gather (S := insert (helper D) S) (Set.mem_insert _ _) h
  exact ⟨U,(helper_build S D).thenBuild hu,(Set.subset_insert _ _).trans hk,hv⟩

def spike (i : Fin n) : BitString n := fun j => decide (j = i)

def singletons (h : BooleanFunction n) : Finset (Fin n) :=
  univ.filter fun i => h (spike i) = true

@[simp] theorem singletons_mem {h : BooleanFunction n} {i : Fin n} :
    i ∈ singletons h ↔ h (spike i) = true := by simp [singletons]

@[simp] theorem target_singletons (T : Triple n) : singletons (target T) = T.val := by
  ext i
  simp [target,clause,spike]

theorem target_injective : Function.Injective (target (n := n)) := by
  intro T U he
  exact Subtype.ext (by simpa using congrArg singletons he)

theorem target_not_input (T : Triple n) : target T ∉ inputs n := by
  rintro ⟨i,hi⟩
  have he : singletons (fun x : BitString n => x i) = {i} := by ext; simp [spike,eq_comm]
  change (fun x : BitString n => x i) = target T at hi
  rw [hi,target_singletons] at he
  have ht := T.property
  rw [he,card_singleton] at ht
  contradiction

end QGCT.Gap.Cover
