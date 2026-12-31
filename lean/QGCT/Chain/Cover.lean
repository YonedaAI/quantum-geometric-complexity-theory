module

public import QGCT.Chain.Rows

/-!
# A covering by groups of rows of diameter at most twice the error
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Chain

open Matrix
variable {I J : Type*} [LinearOrder I] [Fintype J]
variable {U A : Matrix I J ℝ} {w : J → ℝ} {ε : ℝ}

theorem centers (e : 0 ≤ ε) (t : Finset I) (ht : ∀ i ∈ t, ε < mass w U i) :
    ∃ s ⊆ t, Pack w ε U s ∧
      ∀ i ∈ t, ∃ a ∈ s, a ≤ i ∧ mass w U i ≤ mass w U a + 2*ε := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases hn : t.Nonempty
    · let a := t.min' hn
      have ha : a ∈ t := min'_mem _ _
      let u := t.filter fun i => mass w U a + 2*ε < mass w U i
      have hu : u ⊂ t := by
        refine ⟨filter_subset _ _,fun h => ?_⟩
        have he := (mem_filter.mp (h ha)).2
        linarith
      obtain ⟨s,hsub,hp,hc⟩ := ih u hu (fun i hi => ht i (hu.1 hi))
      have his : insert a s ⊆ t := insert_subset ha (hsub.trans hu.1)
      refine ⟨insert a s, his, ⟨fun i h => ht i (his h),?_⟩,?_⟩
      · intro i hi j hj hij
        rcases mem_insert.mp hj with rfl|hj
        · exact ((min'_le t _ (his hi)).not_gt hij).elim
        rcases mem_insert.mp hi with rfl|hi
        · exact (mem_filter.mp (hsub hj)).2
        exact hp.2 _ hi _ hj hij
      intro i hi
      by_cases he : mass w U i ≤ mass w U a + 2*ε
      · exact ⟨a,mem_insert_self _ _,min'_le _ _ hi,he⟩
      obtain ⟨b,hb,hbi,hb'⟩ := hc _ (mem_filter.mpr ⟨hi,lt_of_not_ge he⟩)
      exact ⟨b,mem_insert_of_mem hb,hbi,hb'⟩
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,by simp [Pack]⟩

variable [Fintype I]

theorem end_row (w : J → ℝ) (U : Matrix I J ℝ) (e : 0 ≤ ε) (a : I) :
    ∃ b, mass w U b ≤ mass w U a + 2*ε ∧
      ∀ i, mass w U i ≤ mass w U a + 2*ε → i ≤ b := by
  let t := univ.filter fun i => mass w U i ≤ mass w U a + 2*ε
  have ht : t.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,by linarith⟩⟩
  exact ⟨t.max' ht,(mem_filter.mp (max'_mem t ht)).2,
    fun i hi => le_max' t i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
end QGCT.Chain
