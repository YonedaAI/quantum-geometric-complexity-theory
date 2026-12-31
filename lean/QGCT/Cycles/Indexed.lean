module

public import QGCT.Cycles.Rectangles

/-!
# A family with arbitrary cross-incidences and a common pivotal set

Row i is enabled by its own selector and at least one of its private
wire or its adjacent column wires. Two-wire inputs read all matrix entries.
The private wires witness a linear price lower bound independently of the
matrix entries.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Rectangles

open Marking Closure
variable {I : Type*}

abbrev Wires (I Y : Type*) := I ⊕ I ⊕ Y

def indexed (A : I → Y → Bool) : Family (Wires I Y) I where
  left i := {Sum.inl i}
  right i := {x | match x with
    | .inl _ => False
    | .inr (.inl k) => k=i
    | .inr (.inr j) => A i j=true}

variable {A B : I → Y → Bool} {T : Set (Wires I Y)}

theorem indexed_iff :
    (indexed A).accepts T ↔ ∃ i, Sum.inl i∈T ∧
      (Sum.inr (.inl i)∈T ∨ ∃ j, Sum.inr (.inr j)∈T ∧ A i j=true) := by
  constructor
  · rintro ⟨i,⟨a,ha,he⟩,b,hb,hf⟩
    have he' : a=Sum.inl i := he
    refine ⟨i,he' ▸ ha,?_⟩
    rcases b with x|k|j
    · exact False.elim hf
    · exact .inl ((show k=i from hf) ▸ hb)
    exact .inr ⟨j,hb,hf⟩
  rintro ⟨i,hi,h|⟨j,hj,ha⟩⟩
  · exact ⟨i,⟨_,hi,rfl⟩,_,h,rfl⟩
  exact ⟨i,⟨_,hi,rfl⟩,_,hj,ha⟩

def probe (i : I) (j : Y) : Set (Wires I Y) := {Sum.inl i,Sum.inr (.inr j)}

theorem probe_iff (A : I → Y → Bool) (i : I) (j : Y) :
    (indexed A).accepts (probe i j) ↔ A i j=true := by
  simp [indexed_iff,probe]

theorem indexed_injective :
    Function.Injective (fun A : I → Y → Bool => (indexed A).accepts) := by
  intro A B h
  change (indexed A).accepts=(indexed B).accepts at h
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [← probe_iff,← probe_iff,h]

variable [Fintype I]

def selectors (I Y : Type*) [Fintype I] : Finset (Wires I Y) :=
  univ.image Sum.inl

@[simp] theorem selectors_card : #(selectors I Y)=Fintype.card I := by
  rw [selectors,card_image_of_injective _ Sum.inl_injective,card_univ]

theorem common_pivotal (A : I → Y → Bool) : Pivotal (indexed A).accepts (selectors I Y) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  let T : Set (Wires I Y) := insert (Sum.inr (.inl i)) (selectors I Y : Set (Wires I Y))
  refine ⟨T,Set.subset_insert _ _,indexed_iff.mpr ⟨i,?_,.inl (Set.mem_insert _ _)⟩,?_⟩
  · simp [T,selectors]
  simp [indexed_iff,T,selectors]

theorem indexed_lower {K L J : Type*} [Field K] [Fintype L] [DecidableEq L]
    {P : BinaryPool (Wires I Y) L J} {b : ℕ}
    (h : Realizes K P b (indexed A).accepts) (hi : 1<Fintype.card I) :
    Fintype.card I ≤ 2*b ∧ 2+Fintype.card I ≤ Fintype.card L := by
  have hh := common_pivotal A
  have hs : 1<#(selectors I Y) := by simpa using hi
  simpa only [selectors_card] using And.intro (h.pivotal_rank hh hs) (h.pivotal_rows hh hs)

end Rectangles

end Switching

end QGCT.Cycles
