module

public import QGCT.Gap.PeriodBoundary

/-!
# A spanning set of tight rows through elementary perturbations

Whenever the rows span, every feasible point has a refinement
with at least its tight constraints and a full set of active rows.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Submodule

variable {A : ι → κ → ℝ} {d : ι → ℝ} {x : κ → ℝ}

def slack (A : ι → κ → ℝ) (d : ι → ℝ) (x : κ → ℝ) (i : ι) :=
  A i ⬝ᵥ x - d i

def tight (A : ι → κ → ℝ) (d : ι → ℝ) (x : κ → ℝ) :=
  univ.filter fun i => slack A d x i = 0

def Feasible (A : ι → κ → ℝ) (d : ι → ℝ) (x : κ → ℝ) :=
  ∀ i, 0 ≤ slack A d x i

@[simp] theorem mem_tight (i : ι) :
    i ∈ tight A d x ↔ slack A d x i = 0 := by simp [tight]

omit [Fintype ι] in
theorem null_vector {s : Set (κ → ℝ)} (h : span ℝ s ≠ ⊤) :
    ∃ z : κ → ℝ, z ≠ 0 ∧ ∀ a ∈ s, a ⬝ᵥ z = 0 := by
  obtain ⟨f,hf,he⟩ := (span ℝ s).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  let z i := f (Pi.basisFun ℝ κ i)
  have hr (a : κ → ℝ) : a ⬝ᵥ z = f a := by
    have ht := congrArg f ((Pi.basisFun ℝ κ).sum_repr a)
    simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,z,dotProduct] using ht
  refine ⟨z,?_,?_⟩
  · intro hz
    apply hf
    apply LinearMap.ext
    intro a
    rw [← hr,hz,dotProduct_zero]
    rfl
  intro a ha
  rw [hr]
  exact he (subset_span ha)

def Separates (A : ι → κ → ℝ) :=
  ∀ z : κ → ℝ, z ≠ 0 → ∃ i, A i ⬝ᵥ z ≠ 0

theorem direction (ha : Separates A)
    (h : span ℝ (A '' (tight A d x : Set ι)) ≠ ⊤) :
    ∃ z : κ → ℝ, (∀ i ∈ tight A d x, A i ⬝ᵥ z = 0) ∧ ∃ i, 0 < A i ⬝ᵥ z := by
  obtain ⟨z,hz,hv⟩ := null_vector h
  obtain ⟨i,hi⟩ := ha z hz
  have hg (j) (hj : j ∈ tight A d x) : A j ⬝ᵥ z = 0 := hv _ ⟨j,hj,rfl⟩
  rcases lt_or_gt_of_ne hi with hi|hi
  · exact ⟨-z,fun j hj => by rw [dotProduct_neg,hg j hj,neg_zero],
      i,by rw [dotProduct_neg]; exact neg_pos.mpr hi⟩
  exact ⟨z,hg,i,hi⟩

theorem improve (ha : Separates A) (hx : Feasible A d x)
    (h : span ℝ (A '' (tight A d x : Set ι)) ≠ ⊤) :
    ∃ y, Feasible A d y ∧ tight A d x ⊂ tight A d y := by
  obtain ⟨z,hz,hp⟩ := direction ha h
  obtain ⟨t,_,ht,i,hi,he⟩ :=
    boundary _ (fun i => A i ⬝ᵥ z) hx (fun i hs => hz i ((mem_tight i).mpr hs)) hp
  let y := x - t • z
  have hy (j) : slack A d y j = slack A d x j - t*(A j ⬝ᵥ z) := by
    simp only [slack,y,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    ring
  refine ⟨y,fun j => by rw [hy]; exact ht j,?_,?_⟩
  · intro j hj
    rw [mem_tight,hy,hz j hj,mul_zero,sub_zero]
    exact (mem_tight j).mp hj
  exact fun hn => hi.ne' ((mem_tight i).mp (hn (by rw [mem_tight,hy,he] : i ∈ tight A d y)))

theorem corner (ha : Separates A) (hx : Feasible A d x) :
    ∃ y, Feasible A d y ∧ tight A d x ⊆ tight A d y ∧
      span ℝ (A '' (tight A d y : Set ι)) = ⊤ := by
  let candidates := (univ : Finset (Finset ι)).filter fun s =>
    ∃ y, Feasible A d y ∧ tight A d x ⊆ s ∧ tight A d y = s
  have h : candidates.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,x,hx,Subset.rfl,rfl⟩⟩
  obtain ⟨s,hs,hm⟩ := candidates.exists_max_image Finset.card h
  obtain ⟨y,hy,ht,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨y,hy,ht,?_⟩
  by_contra he
  obtain ⟨z,hz,hg⟩ := improve ha hy he
  exact (card_lt_card hg).not_ge (hm _ (mem_filter.mpr
    ⟨mem_univ _,z,hz,ht.trans hg.1,rfl⟩))

end QGCT.Gap.Cover.Determinants
