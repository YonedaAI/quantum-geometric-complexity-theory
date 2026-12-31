module

public import QGCT.Gap.PeriodDirection

/-!
# A dual refinement preserving or increasing objective value

A linear dependence among nonzero nonnegative rows has
coefficients of both signs. Either orientation is available
when reducing the support of the dual solution.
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

theorem Standard.both_signs (g : Standard A) (hy : mix A y = 0)
    (he : ∃ i, 0 < y i) : ∃ i, y i < 0 := by
  by_contra! hn
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := g.positive i
  have h := congrFun hy j
  simp only [mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  have hm := single_le_sum (f:=fun t => y t*A t j)
    (fun t _ => mul_nonneg (hn t) (g.nonneg t j)) (mem_univ i)
  exact (mul_pos hi hj).not_ge (hm.trans_eq h)

theorem oriented_relation (g : Standard A) (d : ι → ℝ)
    (h : ¬LinearIndepOn ℝ A (live y : Set ι)) :
    ∃ v : ι → ℝ, mix A v = 0 ∧ (∀ i, y i = 0 → v i = 0) ∧
      v ⬝ᵥ d ≤ 0 ∧ ∃ i, 0 < v i := by
  obtain ⟨v,hv,hz,hp⟩ := relation h
  rcases le_total (v ⬝ᵥ d) 0 with he|he
  · exact ⟨v,hv,hz,he,hp⟩
  obtain ⟨i,hi⟩ := g.both_signs hv hp
  exact ⟨-v,by simpa [mix] using congrArg Neg.neg hv,
    fun i ht => by simp [hz i ht],by rw [neg_dotProduct]; exact neg_nonpos.mpr he,
    i,neg_pos.mpr hi⟩

theorem increase (g : Standard A) (d : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (h : ¬LinearIndepOn ℝ A (live y : Set ι)) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ mix A w = mix A y ∧ y ⬝ᵥ d ≤ w ⬝ᵥ d ∧ live w ⊂ live y := by
  obtain ⟨v,hv,hz,hc,he⟩ := oriented_relation g d h
  obtain ⟨t,hp,ht,i,hi,hq⟩ := boundary y v hy hz he
  let w := y - t • v
  refine ⟨w,ht,?_,?_,?_,?_⟩
  · have hs := congrArg (fun r => t • r) hv
    simp only [mix,Finset.smul_sum,smul_smul,smul_zero] at hs
    simp only [mix,w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,sum_sub_distrib,hs,sub_zero]
  · rw [show w = y - t • v from rfl,sub_dotProduct,smul_dotProduct,smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hc]
  · intro j hj
    rw [mem_live] at hj ⊢
    exact fun hh => hj (by simp [w,hh,hz j hh])
  exact fun hn => ((mem_live i).mp (hn ((mem_live i).mpr hi.ne'))) hq

theorem valuable (g : Standard A) (d : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ mix A w = mix A y ∧ y ⬝ᵥ d ≤ w ⬝ᵥ d ∧ live w ⊆ live y ∧
      LinearIndepOn ℝ A (live w : Set ι) := by
  let candidates := (univ : Finset (Finset ι)).filter fun s =>
    ∃ w, (∀ i, 0 ≤ w i) ∧ mix A w = mix A y ∧ y ⬝ᵥ d ≤ w ⬝ᵥ d ∧ s ⊆ live y ∧ live w = s
  have h : candidates.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,y,hy,rfl,le_rfl,Subset.rfl,rfl⟩⟩
  obtain ⟨s,hs,hm⟩ := candidates.exists_min_image Finset.card h
  obtain ⟨w,hw,he,hc,ht,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨w,hw,he,hc,ht,?_⟩
  by_contra hn
  obtain ⟨z,hz,hq,hr,hg⟩ := increase g d hw hn
  exact (card_lt_card hg).not_ge (hm _ (mem_filter.mpr
    ⟨mem_univ _,z,hz,hq.trans he,hc.trans hr,hg.1.trans ht,rfl⟩))

end QGCT.Gap.Cover.Determinants
