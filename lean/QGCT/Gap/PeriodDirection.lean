module

public import QGCT.Gap.PeriodScale

/-!
# Refinements that do not increase primal cost

Coordinate constraints ensure that a nonzero direction with
nonnegative coordinate sum must use up at least one slack.
Hence it can be followed up to a new tight constraint.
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

structure Standard (A : ι → κ → ℝ) : Prop where
  axis : ∀ j, ∃ i, ∀ z, A i ⬝ᵥ z = z j
  nonneg : ∀ i j, 0 ≤ A i j
  positive : ∀ i, ∃ j, 0 < A i j

theorem Standard.separates (g : Standard A) : Separates A := by
  intro z hz
  by_contra! h
  apply hz
  funext j
  obtain ⟨i,hi⟩ := g.axis j
  exact (hi z).symm.trans (h i)

omit [Fintype ι] in
theorem orient {s : Set ι} (hn : span ℝ (A '' s) ≠ ⊤) :
    ∃ z : κ → ℝ, z ≠ 0 ∧ 0 ≤ 1 ⬝ᵥ z ∧ (∀ i ∈ s, A i ⬝ᵥ z = 0) := by
  obtain ⟨z,hz,h⟩ := null_vector hn
  have hh (i) (hi : i ∈ s) : A i ⬝ᵥ z = 0 := h _ ⟨i,hi,rfl⟩
  rcases le_total 0 (1 ⬝ᵥ z) with he|he
  · exact ⟨z,hz,he,hh⟩
  exact ⟨-z,neg_ne_zero.mpr hz,by rw [dotProduct_neg]; exact neg_nonneg.mpr he,
    fun i hi => by rw [dotProduct_neg,hh i hi,neg_zero]⟩

omit [Fintype ι] in
theorem Standard.loss (g : Standard A) (z : κ → ℝ) (hz : z ≠ 0) (hc : 0 ≤ 1 ⬝ᵥ z) :
    ∃ i, 0 < A i ⬝ᵥ z := by
  by_contra! he
  have hu (j) : z j ≤ 0 := by
    obtain ⟨i,hi⟩ := g.axis j
    exact (hi z).symm.trans_le (he i)
  have ht : (∑ j, z j) = 0 :=
    le_antisymm (sum_nonpos fun j _ => hu j) (by simpa [dotProduct] using hc)
  exact hz (funext fun j => (sum_eq_zero_iff_of_nonpos (fun j _ => hu j)).mp ht j (mem_univ j))

theorem cheaper (g : Standard A) (hx : Feasible A d x)
    (hn : span ℝ (A '' (tight A d x : Set ι)) ≠ ⊤) :
    ∃ z, Feasible A d z ∧ 1 ⬝ᵥ z ≤ 1 ⬝ᵥ x ∧ tight A d x ⊂ tight A d z := by
  obtain ⟨z,hz,hc,hq⟩ := orient hn
  obtain ⟨t,hp,ht,i,hi,he⟩ := boundary _ _ hx
    (fun i hs => hq i ((mem_tight i).mpr hs)) (g.loss z hz hc)
  let u := x - t • z
  have hu (j) : slack A d u j = slack A d x j - t*(A j ⬝ᵥ z) := by
    simp only [slack,u,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    ring
  refine ⟨u,fun j => by rw [hu]; exact ht j,?_,?_,?_⟩
  · rw [show u = x - t • z from rfl,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_le_self _ (mul_nonneg hp.le hc)
  · intro j hj
    rw [mem_tight,hu,hq j hj,mul_zero,sub_zero]
    exact (mem_tight j).mp hj
  exact fun h => hi.ne' ((mem_tight i).mp (h (by rw [mem_tight,hu,he] : i ∈ tight A d u)))

theorem cheapest (g : Standard A) (hx : Feasible A d x) :
    ∃ z, Feasible A d z ∧ 1 ⬝ᵥ z ≤ 1 ⬝ᵥ x ∧ tight A d x ⊆ tight A d z ∧
      span ℝ (A '' (tight A d z : Set ι)) = ⊤ := by
  let candidates := (univ : Finset (Finset ι)).filter fun s =>
    ∃ z, Feasible A d z ∧ 1 ⬝ᵥ z ≤ 1 ⬝ᵥ x ∧ tight A d x ⊆ s ∧ tight A d z = s
  have h : candidates.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,x,hx,le_rfl,Subset.rfl,rfl⟩⟩
  obtain ⟨s,hs,hm⟩ := candidates.exists_max_image Finset.card h
  obtain ⟨z,hz,hc,ht,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨z,hz,hc,ht,?_⟩
  by_contra he
  obtain ⟨v,hv,hq,hg⟩ := cheaper g hz he
  exact (card_lt_card hg).not_ge (hm _ (mem_filter.mpr
    ⟨mem_univ _,v,hv,hq.trans hc,ht.trans hg.1,rfl⟩))

end QGCT.Gap.Cover.Determinants
