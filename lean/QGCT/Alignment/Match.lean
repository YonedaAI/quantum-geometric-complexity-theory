module

public import QGCT.Alignment.Rows

/-!
# Unique permutation matching the entire witness tables
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Alignment

open Cslib
variable {I : Type*} [LinearOrder I] {o i j : I} {g : I → Bool}

variable [Fintype I]

theorem active_row (ho : g o = false) (hi : i = o ∨ g i = true)
    (h : (Quantum.accepting (source o g i)).Nonempty) :
    source o g i = reference o g ((Quantum.accepting (source o g i)).max' h) := by
  let S := Quantum.accepting (source o g i)
  let a := S.max' h
  have hm : source o g i a = true := (mem_filter.mp (S.max'_mem h)).2
  have ha := (source_active hi).mp hm
  have hne : a ≠ o := by intro h₀; have ht := ha.1; simp [h₀,ho] at ht
  change source o g i = reference o g a
  funext j
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hj
    have h' : j ≤ a := S.le_max' _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
    simp [reference,hne,ha.1,((source_active hi).mp hj).1,h']
  · intro hj
    have h' := reference_le hj
    apply (source_active hi).mpr
    have hg : g j = true := by simpa [reference,hne,ha.1,h'] using hj
    exact ⟨hg,ha.2.imp_right (h'.trans_lt ·)⟩

theorem match_row (ho : g o = false) (i : I) : ∃ j, source o g i = reference o g j := by
  by_cases hi : i = o ∨ g i = true
  · by_cases h : (Quantum.accepting (source o g i)).Nonempty
    · exact ⟨_,active_row ho hi h⟩
    refine ⟨o, ?_⟩
    rw [reference_root]
    funext j
    exact Bool.eq_false_iff.mpr fun hv => h ⟨j,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  push Not at hi
  refine ⟨i,?_⟩
  funext j
  simp [reference,source,hi.1,hi.2]

/-- Pick the matching row. Finiteness and injectivity make it a permutation. -/
def shuffle (ho : g o = false) : Equiv.Perm I :=
  Equiv.ofBijective (fun i => (match_row ho i).choose)
    (Finite.injective_iff_bijective.mp (by
      intro i j h
      apply source_injective o g
      rw [(match_row ho i).choose_spec, (match_row ho j).choose_spec]
      exact congrArg _ h))

theorem matches_row (ho : g o = false) (i : I) :
    source o g i = reference o g (shuffle ho i) :=
  (match_row ho i).choose_spec

theorem forced (ho : g o = false) (f : I → I)
    (hf : ∀ i, source o g i = reference o g (f i)) :
    f = shuffle ho := by
  funext i
  exact reference_injective o g ((hf i).symm.trans (matches_row ho i))

theorem equal_law (ho : g o = false) {R : Type*} [AddCommMonoid R] (F : (I → Bool) → R) :
    ∑ i, F (source o g i) = ∑ i, F (reference o g i) := by
  simp_rw [matches_row ho]
  exact Equiv.sum_comp (shuffle ho) (fun i => F (reference o g i))
end QGCT.Alignment
