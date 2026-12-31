module

public import QGCT.Chain.Rows

/-!
# Each separated increment forces an independent row direction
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

variable {s : Finset I}

def NewSupport (U : Matrix I J ℝ) (s : Finset I) (i : I) (v : J → ℝ) :=
  ∀ b, v b ≠ 0 → U i b = 1 ∧ ∀ j ∈ s, j < i → U j b = 0

theorem new_step (h : Nested U) (hw : ∀ j, 0 ≤ w j)
    (hp : Pack w ε U s) (hc : Close w ε U A) (i : s) :
    ∃ v u : J → ℝ, u ∈ Submodule.span ℝ (Set.range A.row) ∧
      NewSupport U s i v ∧ cost w (v-u) < cost w v := by
  have hm (k : I) : A.row k ∈ Submodule.span ℝ (Set.range A.row) :=
    Submodule.subset_span (Set.mem_range_self k)
  let t := s.filter (· < i.val)
  by_cases ht : t.Nonempty
  · let k := t.max' ht
    obtain ⟨hk,hki⟩ := mem_filter.mp (show k ∈ t from max'_mem t ht)
    refine ⟨U.row i - U.row k, A.row i - A.row k, Submodule.sub_mem _ (hm _) (hm _),?_,?_⟩
    · intro b hb
      change U i b - U k b ≠ 0 at hb
      have ht' := lt_of_le_of_ne (h.ordered hki.le b) (Ne.symm (sub_ne_zero.mp hb))
      have hh : U i b = 1 ∧ U k b = 0 := by
        rcases h.bits i b with h₁|h₁ <;> rcases h.bits k b with h₂|h₂ <;>
          constructor <;> linarith
      refine ⟨hh.1,fun j hj hji => ?_⟩
      have hjk : j ≤ k := le_max' _ _ (show j ∈ t from mem_filter.mpr ⟨hj,hji⟩)
      have hlo := h.ordered hjk b
      exact (h.bits j b).resolve_right (by linarith [hh.2])
    rw [distance h w hki.le]
    exact lt_of_le_of_lt (step_error hw hc k i) (by linarith only [hp.2 k hk i i.property hki])
  refine ⟨U.row i,A.row i,hm i,?_,?_⟩
  · intro b hb
    refine ⟨(h.bits i b).resolve_left hb,fun j hj hji => ?_⟩
    exact (ht ⟨j,mem_filter.mpr ⟨hj,hji⟩⟩).elim
  rw [row_cost h w]
  exact (hc i).trans_lt (hp.1 _ i.property)

theorem rank_lower [Fintype I] (h : Nested U) (hw : ∀ j, 0 ≤ w j)
    (hp : Pack w ε U s) (hc : Close w ε U A) : s.card ≤ A.rank := by
  choose v u hu hv hc using new_step h hw hp hc
  have hs : ∀ i j : s, i ≠ j → ∀ b, v i b = 0 ∨ v j b = 0 := by
    intro i j hij b
    by_contra! hb
    obtain ⟨hi,hi'⟩ := hv i b hb.1
    obtain ⟨hj,hj'⟩ := hv j b hb.2
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact one_ne_zero (hi.symm.trans (hj' i i.property h'))
    exact one_ne_zero (hj.symm.trans (hi' j j.property h'))
  have hi := independence hw v u hs hc
  have he : Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range A.row) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hu i)
  have hh := Submodule.finrank_mono he
  rwa [finrank_span_eq_card hi,Fintype.card_coe,Matrix.finrank_span_range_row] at hh
end QGCT.Chain
