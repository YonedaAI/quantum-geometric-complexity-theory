module

public import QGCT.Masking.QueryEntropyComparison

/-!
# The exact gate budget of a mixed minterm

The positive literals can be conjoined directly. A single negation
of the disjunction of the remaining inputs accounts for every
negative literal. The total is one gate per fixed coordinate.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.QueryComplexity
open QGCT.Moments QGCT.Batch QGCT.Voting
open scoped Classical

namespace Coherent.Table

variable {N : ℕ} {R : BooleanFunction N} {x : BitString N}

theorem folds (S : Finset (Fin N)) (h : S.Nonempty) :
    Synthesis interpretation (inputs N)
      {fun y => decide (∀ i ∈ S, y i = true)} (#S-1) ∧
    Synthesis interpretation (inputs N)
      {fun y => decide (∃ i ∈ S, y i = true)} (#S-1) := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert i S hi ih =>
    have hu : Synthesis interpretation (inputs N) {fun y => y i} 0 := Synthesis.of_mem ⟨i,rfl⟩
    rcases eq_empty_or_nonempty S with rfl|hS
    · simpa using And.intro hu hu
    obtain ⟨ha,ho⟩ := ih hS
    have h₁ : (fun y : BitString N => decide (∀ j ∈ insert i S, y j = true)) =
        fun y => y i && decide (∀ j ∈ S, y j = true) := by
      funext y
      simp
    have h₂ : (fun y : BitString N => decide (∃ j ∈ insert i S, y j = true)) =
        fun y => y i || decide (∃ j ∈ S, y j = true) := by
      funext y
      simp
    rw [h₁,h₂,card_insert_of_notMem hi,show #S+1-1 = 0+(#S-1)+1 by
      have := card_pos.mpr hS; omega]
    exact ⟨hu.and ha,hu.or ho⟩

theorem minterm (S : Finset (Fin N)) (hS : IsCertificate R x S)
    (hx : R x = true) (ht : R ⊤ = false) (hb : R ⊥ = false) :
    ∃ T : BooleanFunction N, T x = true ∧ (∀ y, T y = true → R y = true) ∧ size T ≤ #S := by
  let A := S.filter (fun i => x i = true)
  let B := S.filter (fun i => ¬x i = true)
  have ha : A.Nonempty := by
    by_contra hh
    have h : R ⊥ = R x := hS ⊥ fun i hi => by
      change false = x i
      by_contra! h
      exact hh ⟨i,mem_filter.mpr ⟨hi,Bool.eq_true_of_not_eq_false (Ne.symm h)⟩⟩
    simp [hb,hx] at h
  have hb' : B.Nonempty := by
    by_contra hh
    have h : R ⊤ = R x := hS ⊤ fun i hi => by
      change true = x i
      by_contra! h
      exact hh ⟨i,mem_filter.mpr ⟨hi,Ne.symm h⟩⟩
    simp [ht,hx] at h
  let T : BooleanFunction N := fun y =>
    decide (∀ i ∈ A, y i = true) && !decide (∃ i ∈ B, y i = true)
  have he (y) : T y = true ↔ (∀ i ∈ A, y i = true) ∧ ¬ (∃ i ∈ B, y i = true) := by
    simp [T]
  refine ⟨T,(he x).mpr ⟨fun _ hi => (mem_filter.mp hi).2,
    fun ⟨_,hi,h⟩ => (mem_filter.mp hi).2 h⟩,?_,?_⟩
  · intro y hy
    obtain ⟨hy₁,hy₂⟩ := (he y).mp hy
    refine (hS y ?_).trans hx
    intro i hi
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => by_contra fun h' => hy₂ ⟨i,mem_filter.mpr ⟨hi,h'⟩,h⟩,
      fun h => hy₁ _ (mem_filter.mpr ⟨hi,h⟩)⟩
  apply ((folds A ha).1.and (folds B hb').2.not).complexity_le.trans
  have hcard : #A+#B = #S := card_filter_add_card_filter_not _
  have := card_pos.mpr ha
  have := card_pos.mpr hb'
  omega

end Coherent.Table

end QGCT.Masking
