module

public import QGCT.Gap.LibraryTrim

/-!
# Exchange operations confined to a library

Every pool taken or produced by a permitted move is a subset of U.
Temporary auxiliary moves erase or restore the external part of
a pool and project to identity steps inside U.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A B : Multiset (Pool n)} {m : Move (Pool n)}

def Inside (U : Pool n) (A : Multiset (Pool n)) := ∀ S ∈ A, S ⊆ U

@[simp] theorem inside_one : Inside U {S} ↔ S ⊆ U := by simp [Inside]

@[simp] theorem inside_add : Inside U (A+B) ↔ Inside U A ∧ Inside U B := by
  simp only [Inside,Multiset.mem_add]
  grind

def allowed (U : Pool n) :=
  (rules n).filter fun m => Inside U m.take ∧ Inside U m.give

theorem mem_allowed : m ∈ allowed U ↔ m ∈ rules n ∧ Inside U m.take ∧ Inside U m.give :=
  mem_filter

theorem genuine (h : Run (allowed U) A B c) : Run (rules n) A B c := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih => exact .cons m (mem_allowed.mp hm).1 Z ih

theorem seed_in (hi : inputs n ⊆ U) : seed n ∈ allowed U :=
  mem_allowed.mpr ⟨(mem_rules _).mpr (.inl rfl),by simp [seed],by simpa [seed]⟩

theorem discard_in (hs : S ⊆ U) (he : T ⊆ S) : Batch.discard S T ∈ allowed U :=
  mem_allowed.mpr ⟨(mem_rules _).mpr (.inr (.inl ⟨S,T,he,rfl⟩)),
    inside_one.mpr hs,inside_one.mpr (he.trans hs)⟩

theorem exchange_in (hs : S ⊆ U) (ht : T ⊆ U) : exchange S T ∈ allowed U :=
  mem_allowed.mpr ⟨(mem_rules _).mpr (.inr (.inr (.inl ⟨S,T,rfl⟩))),
    inside_add.mpr ⟨inside_one.mpr hs,inside_one.mpr ht⟩,
    inside_add.mpr ⟨inside_one.mpr (Set.union_subset hs ht),
      inside_one.mpr (Set.inter_subset_left.trans hs)⟩⟩

theorem gate_in (hs : S ⊆ U) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) (ho : applyGate o v ∈ U) : Batch.gate S o v ∈ allowed U :=
  mem_allowed.mpr ⟨(mem_rules _).mpr (.inr (.inr (.inr ⟨S,o,v,hv,rfl⟩))),
    inside_one.mpr hs,inside_one.mpr (Set.insert_subset ho hs)⟩

def padded (U : Pool n) :=
  allowed U ∪ (univ.image fun S => Batch.discard S (S ∩ U)) ∪
    (univ.image fun S => Batch.discard (S ∩ U) S)

theorem mem_padded : m ∈ padded U ↔ m ∈ allowed U ∨
    (∃ S, Batch.discard S (S ∩ U) = m) ∨ (∃ S, Batch.discard (S ∩ U) S = m) := by
  simp [padded]

theorem include_run (h : Run (allowed U) A B c) : Run (padded U) A B c := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih => exact .cons m (mem_padded.mpr (.inl hm)) Z ih

def cut (U : Pool n) (A : Multiset (Pool n)) := A.map (· ∩ U)

@[simp] theorem cut_one : cut U {S} = {S ∩ U} := by simp [cut]

@[simp] theorem cut_add : cut U (A+B) = cut U A + cut U B := by simp [cut]

theorem Inside.cut_eq (h : Inside U A) : cut U A = A := by
  unfold cut
  calc
    _ = A.map id := Multiset.map_congr rfl fun _ hs => Set.inter_eq_self_of_subset_left (h _ hs)
    _ = _ := Multiset.map_id _

theorem project_step (hm : m ∈ padded U) :
    Run (allowed U) (cut U m.take) (cut U m.give) m.cost := by
  rcases mem_padded.mp hm with he | ⟨S,rfl⟩ | ⟨S,rfl⟩
  · obtain ⟨_,ht,hg⟩ := mem_allowed.mp he
    rw [ht.cut_eq,hg.cut_eq]
    exact .single _ he
  all_goals
    simp only [Batch.discard,cut_one,Set.inter_assoc,Set.inter_self]
    exact .refl _

theorem project_run (h : Run (padded U) A B c) :
    Run (allowed U) (cut U A) (cut U B) c := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih =>
    rw [cut_add] at ih ⊢
    exact ((project_step hm).right _).trans ih

end QGCT.Gap.Library
