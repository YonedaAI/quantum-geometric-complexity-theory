module

public import QGCT.Cycles.Normal

/-!
# A price-sensitive set of marks must split independent row classes
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Marking

variable {I J L K : Type*}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable {P : BinaryPool α I J} {T : Set α} {r : ℕ}

theorem source_iff {x y : I} :
    P.source S x=P.source S y ↔ P.F x=P.F y ∧ ∀ a∈S, P.left a x=P.left a y := by
  simp only [BinaryPool.source,Prod.mk.injEq,funext_iff]
  exact and_congr_right fun _ => ⟨fun h a ha => by simpa [ha] using h a,
    fun h a => by by_cases ha : a∈S <;> simp [ha,h]⟩

theorem source_mono {x y : I} (hs : S⊆T) (h : P.source T x=P.source T y) :
    P.source S x=P.source S y := by
  obtain ⟨hf,hl⟩ := source_iff.mp h
  exact source_iff.mpr ⟨hf,fun a ha => hl a (hs ha)⟩

theorem target_mono {x y : I} (hs : S⊆T) (h : P.source T x=P.target T y) :
    P.source S x=P.target S y := by
  simp only [BinaryPool.source,BinaryPool.target,Prod.mk.injEq,funext_iff] at h ⊢
  refine ⟨h.1,fun a => ?_⟩
  by_cases ha : a∈S
  · simpa [ha,hs ha] using h.2 a
  simp [ha]

def Critical (P : BinaryPool α I J) (F : Finset α) :=
  ∀ a∈F, ∃ x y, P.source ((F : Set α)\{a}) x=P.source ((F : Set α)\{a}) y ∧
    P.left a x≠P.left a y

variable [Fintype I] [DecidableEq I] [Field K] {F : Finset α}

theorem critical_of_loss (h : r∈ranks K P (F : Set α))
    (hl : ∀ a∈F, ∃ s∈ranks K P ((F : Set α)\{a}), s∉ranks K P (F : Set α)) :
    Critical P F := by
  obtain ⟨e,he⟩ := aligned h
  intro a ha
  by_contra! hn
  obtain ⟨s,⟨A,hA,hr⟩,hs⟩ := hl a ha
  apply hs
  refine ⟨A,fun y x hx => ?_,hr⟩
  have hxy : P.source ((F:Set α)\{a}) x=P.source ((F:Set α)\{a}) (e y) :=
    (hA y x hx).trans (target_mono Set.sdiff_subset (he y)).symm
  obtain ⟨hf,hb⟩ := source_iff.mp hxy
  refine Eq.trans ?_ (he y)
  apply source_iff.mpr
  refine ⟨hf,fun b h' => ?_⟩
  by_cases he : b=a
  · subst b
    exact hn x (e y) hxy
  exact hb b ⟨h',he⟩

def classes (P : BinaryPool α I J) (S : Set α) :=
  Nat.card (Set.range (P.source S))

omit [DecidableEq I] in
theorem classes_le (P : BinaryPool α I J) (S : Set α) :
    classes P S ≤ Fintype.card I := by
  rw [classes,Nat.card_eq_fintype_card]
  exact Fintype.card_range_le _

omit [DecidableEq I] in
theorem classes_strict (hs : S⊆T) {x y : I}
    (he : P.source S x=P.source S y) (hne : P.source T x≠P.source T y) :
    classes P S<classes P T := by
  let f : Set.range (P.source T) → Set.range (P.source S) :=
    fun z => ⟨P.source S z.property.choose,_,rfl⟩
  have hf (i : I) : f ⟨P.source T i,i,rfl⟩=⟨P.source S i,i,rfl⟩ :=
    Subtype.ext (source_mono hs (Exists.choose_spec (show ∃ j, P.source T j=P.source T i
      from ⟨i,rfl⟩)))
  simp only [classes,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective f
  · rintro ⟨_,i,rfl⟩
    exact ⟨_,hf i⟩
  intro hi
  exact hne (congrArg Subtype.val (hi ((hf x).trans ((Subtype.ext he).trans (hf y).symm))))

omit [DecidableEq I] in
theorem Critical.bound (h : Critical P F) (D : Finset α) (hd : D⊆F) :
    classes P ∅ + #D ≤ classes P D := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have hh := ih (fun _ hx => hd (mem_insert_of_mem hx))
    obtain ⟨x,y,he,hn⟩ := h a (hd (mem_insert_self a D))
    have hs : (D:Set α)⊆(F:Set α)\{a} := by
      intro b hb
      exact ⟨hd (mem_insert_of_mem hb),fun h' => ha ((show b=a from h') ▸ hb)⟩
    have hh' : classes P D < classes P (insert a D : Finset α) := by
      apply classes_strict (fun _ hx => mem_insert_of_mem hx) (source_mono hs he)
      intro h'
      exact hn ((source_iff.mp h').2 a (mem_insert_self a D))
    rw [card_insert_of_notMem ha]
    omega

omit [DecidableEq I] in
theorem Critical.rows (h : Critical P F) :
    classes P ∅ + #F ≤ Fintype.card I :=
  (h.bound F (Finset.Subset.refl _)).trans (classes_le _ _)

omit [Fintype I] [DecidableEq I] in
theorem Critical.nonempty (h : Critical P F) (hf : F.Nonempty) : Nonempty I := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨x,_⟩ := h a ha
  exact ⟨x⟩

omit [DecidableEq I] in
theorem Critical.strict (h : Critical P F) (hf : F.Nonempty) :
    #F < Fintype.card I := by
  let _ := h.nonempty hf
  have hs : 0 < classes P ∅ := Nat.card_pos
  have hh := h.rows
  omega

end Marking

end Switching

end QGCT.Cycles
