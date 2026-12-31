module

public import QGCT.Gap.TupleTerminalShell

/-!
# Pricing by obstructions to zero-cost terminal generation

Every closed pool gives one test that no terminal gate
violates. If each gate respects at least one of a family
of obstructions then their sum can be priced one unit
below the number of tests.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Terminal

variable {E U V W : Pool n} {x y z : BooleanFunction n} {a c : ℕ}
  {A B C : Multiset (Pool n)} {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}


variable {ι : Type} [Fintype ι] {Z : ι → Pool n}

def misses (Z : ι → Pool n) (S : Pool n) := univ.filter fun i => ¬ S ⊆ Z i

@[simp] theorem misses_iff {i : ι} : i ∈ misses Z S ↔ ¬ S ⊆ Z i := by simp [misses]

theorem miss_mono (Z : ι → Pool n) (h : S ⊆ T) : misses Z S ⊆ misses Z T := by
  intro i hi
  exact misses_iff.mpr (fun ht => misses_iff.mp hi (h.trans ht))

theorem miss_square (Z : ι → Pool n) (S T : Pool n) :
    (misses Z (S ∪ T)).card + (misses Z (S ∩ T)).card ≤ (misses Z S).card + (misses Z T).card := by
  have hu : misses Z (S ∪ T) = misses Z S ∪ misses Z T := by
    ext i
    simp only [misses_iff,Set.union_subset_iff,mem_union,not_and_or]
  have hi : misses Z (S ∩ T) ⊆ misses Z S ∩ misses Z T :=
    subset_inter (miss_mono Z Set.inter_subset_left) (miss_mono Z Set.inter_subset_right)
  rw [hu]
  exact (Nat.add_le_add_left (card_le_card hi) _).trans_eq (card_union_add_card_inter _ _)

def violations (Z : ι → Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) :=
  univ.filter fun i => (∀ j, v j ∈ Z i) ∧ applyGate o v ∉ Z i

def Bounded (Z : ι → Pool n) (b : ℕ) :=
  ∀ o (v : Fin (signature.Arity o) → BooleanFunction n), (violations Z o v).card ≤ b

theorem miss_gate (Z : ι → Pool n) (hv : ∀ i, v i ∈ S) :
    misses Z (insert (applyGate o v) S) ⊆ misses Z S ∪ violations Z o v := by
  intro i hi
  by_cases h : S ⊆ Z i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun j => h (hv j),
      fun hm => misses_iff.mp hi (Set.insert_subset hm h)⟩)
  exact mem_union_left _ (misses_iff.mpr h)

def coverage (hz : ∀ i, Closed E (Z i)) (hb : Bounded Z b) : SubmodPrice n b where
  value S := (misses Z S).card
  mono _ _ h := card_le_card (miss_mono _ h)
  free := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    exact fun i hi => misses_iff.mp hi (hz i).1
  submod := miss_square Z
  step _ o v hv := (card_le_card (miss_gate Z hv)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (hb o v) _))

theorem clean_coverage (hz : ∀ i, Closed E (Z i)) (hb : Bounded Z b) :
    Cheap E (coverage hz hb) := by
  intro S o v hv hx
  apply card_le_card
  intro i hi
  apply misses_iff.mpr
  intro hs
  exact misses_iff.mp hi (Set.insert_subset ((hz i).2 o v (fun j => hs (hv j)) hx) hs)

theorem obstructs (he : Disjoint E (inputs n)) (hz : ∀ i, Closed E (Z i))
    (hb : Bounded Z b) (ht : ∀ i, ¬ E ⊆ Z i) :
    ∃ p : SubmodPrice n b, Fintype.card ι + b*E.ncard ≤ p.value E := by
  rw [exact_integer he Set.Subset.rfl]
  refine ⟨_,clean_coverage hz hb,?_⟩
  have hu : misses Z E = univ := by ext i; simp [ht i]
  change _ ≤ (misses Z E).card
  rw [hu,card_univ]

theorem gate_bound (h : ∀ o (v : Fin (signature.Arity o) → BooleanFunction n),
    ∃ i, (∀ j, v j ∈ Z i) → applyGate o v ∈ Z i) :
    Bounded Z (Fintype.card ι - 1) := by
  intro o v
  obtain ⟨i,hi⟩ := h o v
  have hs : violations Z o v ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hj
    exact hb (hi ha)
  exact (card_le_card hs).trans_eq ((card_erase_of_mem (mem_univ _)).trans
    (congrArg (· - 1) card_univ))

end Terminal

end QGCT.Gap.Tuple