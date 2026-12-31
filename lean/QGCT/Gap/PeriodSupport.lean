module

public import QGCT.Gap.PeriodCorner

/-!
# Reducing a nonnegative representation to independent support

A linear relation on the positive coefficients can be scaled
to eliminate at least one of them while introducing no other
positive coefficients.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Submodule

variable {A : ι → κ → ℝ} {d : ι → ℝ} {x : κ → ℝ}

variable {y : ι → ℝ}

def live (y : ι → ℝ) := univ.filter fun i => y i ≠ 0

@[simp] theorem mem_live (i : ι) : i ∈ live y ↔ y i ≠ 0 := by simp [live]

def mix (A : ι → κ → ℝ) (y : ι → ℝ) := ∑ i, y i • A i

omit [Fintype κ] in
theorem relation (h : ¬LinearIndepOn ℝ A (live y : Set ι)) :
    ∃ g : ι → ℝ, mix A g = 0 ∧ (∀ i, y i = 0 → g i = 0) ∧ ∃ i, 0 < g i := by
  rw [linearIndepOn_iff''] at h
  push Not at h
  obtain ⟨s,g,hs,hg,he,i,_,hi⟩ := h
  have hz (i) (hy : y i = 0) : g i = 0 :=
    hg _ (fun ht => ((mem_live i).mp (hs ht)) hy)
  have hm : mix A g = 0 := by
    refine Eq.trans (sum_subset (subset_univ s) ?_).symm he
    intro i _ hn
    rw [hg _ hn,zero_smul]
  rcases lt_or_gt_of_ne hi with hi|hi
  · exact ⟨fun i => -g i,by simpa [mix] using congrArg Neg.neg hm,
      fun i ht => by simp [hz i ht],i,neg_pos.mpr hi⟩
  exact ⟨g,hm,hz,i,hi⟩

omit [Fintype κ] in
theorem reduce (hy : ∀ i, 0 ≤ y i) (h : ¬LinearIndepOn ℝ A (live y : Set ι)) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ mix A w = mix A y ∧ live w ⊂ live y := by
  obtain ⟨g,hg,hz,he⟩ := relation h
  obtain ⟨t,_,ht,i,hi,hq⟩ := boundary y g hy hz he
  let w j := y j - t*g j
  refine ⟨w,ht,?_,?_,?_⟩
  · have hs := congrArg (fun v => t • v) hg
    simp only [mix,Finset.smul_sum,smul_smul,smul_zero] at hs
    simp only [mix,w,sub_smul,sum_sub_distrib,hs,sub_zero]
  · intro j hj
    rw [mem_live] at hj ⊢
    exact fun hh => hj (by simp [w,hh,hz j hh])
  exact fun hn => ((mem_live i).mp (hn ((mem_live i).mpr hi.ne'))) hq

omit [Fintype κ] in
theorem independent (A : ι → κ → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ mix A w = mix A y ∧ live w ⊆ live y ∧
      LinearIndepOn ℝ A (live w : Set ι) := by
  let candidates := (univ : Finset (Finset ι)).filter fun s =>
    ∃ w, (∀ i, 0 ≤ w i) ∧ mix A w = mix A y ∧ s ⊆ live y ∧ live w = s
  have h : candidates.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,y,hy,rfl,Subset.rfl,rfl⟩⟩
  obtain ⟨s,hs,hm⟩ := candidates.exists_min_image Finset.card h
  obtain ⟨w,hw,he,ht,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨w,hw,he,ht,?_⟩
  by_contra hn
  obtain ⟨z,hz,hq,hg⟩ := reduce hw hn
  exact (card_lt_card hg).not_ge (hm _ (mem_filter.mpr
    ⟨mem_univ _,z,hz,hq.trans he,hg.1.trans ht,rfl⟩))

end QGCT.Gap.Cover.Determinants
