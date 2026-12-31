module

public import QGCT.Gap.LibraryConfinement

/-!
# Exchange programs confined to a set of states

The state family may fail to support preparation of every member.
Auxiliary pools are therefore tracked and restored explicitly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

variable {A B : Multiset (Pool n)} {m : Move (Pool n)}

def Kept (D : Set (Pool n)) (A : Multiset (Pool n)) := ∀ S ∈ A, S ∈ D

@[simp] theorem kept_one : Kept D {S} ↔ S ∈ D := by simp [Kept]

@[simp] theorem kept_add : Kept D (A+B) ↔ Kept D A ∧ Kept D B := by
  simp only [Kept,Multiset.mem_add]
  grind

def moves (D : Set (Pool n)) :=
  (rules n).filter fun m => Kept D m.take ∧ Kept D m.give

theorem mem_moves : m ∈ moves D ↔ m ∈ rules n ∧ Kept D m.take ∧ Kept D m.give :=
  mem_filter

theorem genuine (D : Set (Pool n)) : moves D ⊆ rules n := filter_subset _ _

theorem allows (h : D ⊆ Set.powerset U) : moves D ⊆ allowed U :=
  fun _ hm => let ⟨hr,ht,hg⟩ := mem_moves.mp hm
              mem_allowed.mpr ⟨hr,fun _ hs => h (ht _ hs), fun _ hs => h (hg _ hs)⟩

def project (D : Set (Pool n)) (A : Multiset (Pool n)) := A.filter (· ∈ D)

@[simp] theorem project_one (h : S ∈ D) : project D {S} = {S} := by simp [project,h]

@[simp] theorem project_add : project D (A+B) = project D A + project D B := by simp [project]

theorem kept_project (D : Set (Pool n)) (A : Multiset (Pool n)) : Kept D (project D A) :=
  fun _ hs => (Multiset.mem_filter.mp hs).2

theorem Kept.eq (h : Kept D A) : project D A = A :=
  Multiset.filter_eq_self.mpr h

theorem project_run (h : Run (moves D) A B c) :
    Run (moves D) (project D A) (project D B) c := by
  induction h with
  | refl => exact .refl _
  | cons m hm Z _ ih =>
    obtain ⟨_,ht,hg⟩ := mem_moves.mp hm
    rw [project_add,hg.eq] at ih
    rw [project_add,ht.eq]
    exact .cons _ hm _ ih

theorem project_copies (h : S ∈ D) (N : ℕ) : project D (N • {S}) = N • {S} := by
  induction N with
  | zero => simp [project]
  | succ N ih => rw [add_smul,one_smul,project_add,ih,project_one h]

theorem trim (h₀ : ∅ ∈ D) (ht : T ∈ D)
    (h : Run (moves D) (A + N • {∅}) (A + N • {T}) c) :
    ∃ Z, Kept D Z ∧ Run (moves D) (Z + N • {∅}) (Z + N • {T}) c := by
  refine ⟨_,kept_project D A,?_⟩
  simpa only [project_add,project_copies h₀,project_copies ht] using project_run h

structure Down (D : Set (Pool n)) : Prop where
  initial : inputs n ∈ D
  lower : ∀ {S T}, T ∈ D → S ⊆ T → S ∈ D

namespace Down

variable (h : Down D)

include h

theorem empty : ∅ ∈ D := h.lower h.initial (Set.empty_subset _)

theorem free (hp : Feasible (moves D) p) : p (inputs n) ≤ p ∅ := by
  have hs : seed n ∈ moves D :=
    mem_moves.mpr ⟨(mem_rules _).mpr (.inl rfl),kept_one.mpr h.empty,kept_one.mpr h.initial⟩
  simpa [seed] using hp _ hs

theorem mono (hp : Feasible (moves D) p) (ht : T ∈ D) (he : S ⊆ T) : p S ≤ p T := by
  have hs : Batch.discard T S ∈ moves D :=
    mem_moves.mpr ⟨(mem_rules _).mpr (.inr (.inl ⟨T,S,he,rfl⟩)),
      kept_one.mpr ht,kept_one.mpr (h.lower ht he)⟩
  simpa [Batch.discard] using hp _ hs

theorem square (hp : Feasible (moves D) p) (hu : S ∪ T ∈ D) :
    p (S ∪ T) + p (S ∩ T) ≤ p S + p T := by
  have hs := h.lower hu Set.subset_union_left
  have ht := h.lower hu Set.subset_union_right
  have he : exchange S T ∈ moves D :=
    mem_moves.mpr ⟨(mem_rules _).mpr (.inr (.inr (.inl ⟨S,T,rfl⟩))),
      kept_add.mpr ⟨kept_one.mpr hs,kept_one.mpr ht⟩,
      kept_add.mpr ⟨kept_one.mpr hu,kept_one.mpr (h.lower hs Set.inter_subset_left)⟩⟩
  simpa only [exchange,load_add,load_single,Nat.cast_zero,add_zero] using hp _ he

theorem step (hp : Feasible (moves D) p) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S)
    (ho : insert (applyGate o v) S ∈ D) : p (insert (applyGate o v) S) ≤ p S + 1 := by
  have he : Batch.gate S o v ∈ moves D :=
    mem_moves.mpr ⟨(mem_rules _).mpr (.inr (.inr (.inr ⟨S,o,v,hv,rfl⟩))),
      kept_one.mpr (h.lower ho (Set.subset_insert _ _)),kept_one.mpr ho⟩
  simpa [Batch.gate] using hp _ he

end Down

end QGCT.Gap.Library.Zone
