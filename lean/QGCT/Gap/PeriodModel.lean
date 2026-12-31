module

public import QGCT.Gap.PeriodDualSupport

/-!
# Independent integral refinements with bounded denominators

Any feasible covering point and any feasible dual point
can separately be refined to rational points of at least the
same quality without losing existing zero coordinates.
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

variable {B m N : ℕ}

structure Model (A : ι → κ → ℝ) (d : ι → ℝ) (B : ℕ) : Prop extends Standard A where
  entries : ∀ i j, integral (A i j)
  data : ∀ i, Cleared 1 (d i)
  feasible_pos : ∀ z, Feasible A d z → ∀ j, 0 ≤ z j
  det_bound : ∀ f : κ ↪ ι, (selected A f).det^2 ≤ (B:ℝ)

omit [Fintype κ] in
theorem cleared_dot (hy : ∀ i, Cleared m (y i)) (hd : ∀ i, Cleared 1 (d i)) :
    Cleared m (y ⬝ᵥ d) := by
  choose a ha using hy
  choose b hb using hd
  refine ⟨∑ i, a i*b i,?_⟩
  simp only [dotProduct,Nat.cast_sum,Nat.cast_mul,ha,hb,Nat.cast_one,one_mul,
    mul_sum,mul_assoc]

namespace Model

variable (M : Model A d B)
include M

omit [Fintype ι] in
theorem integral_rhs (i : ι) : integral (d i) := by
  obtain ⟨z,hz⟩ := M.data i
  exact ⟨z,by simpa using hz⟩

omit [Fintype ι] in
theorem integer_matrix (f : κ ↪ ι) (hf : (selected A f).det ≠ 0) :
    ∃ P : Matrix κ κ ℤ, P.map (Int.castRingHom ℝ) = selected A f ∧
      0 < P.det.natAbs ∧ P.det.natAbs^2 ≤ B := by
  choose U hU using M.entries
  let P : Matrix κ κ ℤ := Matrix.of fun j => U (f j)
  have he : P.map (Int.castRingHom ℝ) = selected A f := by
    ext i j
    exact hU _ _
  have hg : (P.det:ℝ) = (selected A f).det := by rw [cast_det,he]
  refine ⟨P,he,Int.natAbs_pos.mpr fun h₀ => hf (by rw [← hg,h₀,Int.cast_zero]),?_⟩
  have ht := M.det_bound f
  rw [← hg,← sq_abs,← cast_abs] at ht
  exact_mod_cast ht

theorem primal (hx : Feasible A d x) :
    ∃ z, Feasible A d z ∧ 1 ⬝ᵥ z ≤ 1 ⬝ᵥ x ∧ tight A d x ⊆ tight A d z ∧
      ∃ k : ℕ, 0 < k ∧ k^2 ≤ B ∧ Cleared k (1 ⬝ᵥ z) := by
  obtain ⟨z,hz,hc,hs,ht⟩ := cheapest M.toStandard hx
  obtain ⟨f,_,hg,hf⟩ := complete (linearIndepOn_empty ℝ A) (Set.empty_subset _) ht
  obtain ⟨P,he,hp,hb⟩ := M.integer_matrix f hf
  refine ⟨z,hz,hc,hs,_,hp,hb,?_⟩
  have ha : selected A f *ᵥ z = d ∘ f := by
    funext i
    exact sub_eq_zero.mp ((mem_tight (A:=A) (x:=z) (d:=d) (f i)).mp (hg ⟨i,rfl⟩))
  rw [dotProduct_comm]
  apply cleared_dot _ (fun _ => ⟨1,by simp⟩)
  apply clear P (M.feasible_pos _ hz)
  rw [he,ha]
  exact fun i => M.integral_rhs _

theorem dual (hy : ∀ i, 0 ≤ y i) (hm : mix A y = 1) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ mix A w = 1 ∧ y ⬝ᵥ d ≤ w ⬝ᵥ d ∧ live w ⊆ live y ∧
      ∃ k : ℕ, 0 < k ∧ k^2 ≤ B ∧ Cleared k (w ⬝ᵥ d) := by
  obtain ⟨w,hw,hv,hc,hs,hi⟩ := valuable M.toStandard d hy
  have hs' : span ℝ (A '' Set.univ) = ⊤ := by
    by_contra h
    obtain ⟨z,hz,ht⟩ := null_vector h
    obtain ⟨i,he⟩ := M.toStandard.separates z hz
    exact he (ht _ ⟨i,Set.mem_univ _,rfl⟩)
  obtain ⟨f,hg,_,hf⟩ := complete hi (Set.subset_univ _) hs'
  obtain ⟨P,he,hp,hb⟩ := M.integer_matrix f hf
  refine ⟨w,hw,hv.trans hm,hc,hs,_,hp,hb,?_⟩
  have hr (i) (hi : w i ≠ 0) : i ∈ Set.range f := hg ((mem_live i).mpr hi)
  have ha : (selected A f)ᵀ *ᵥ (w ∘ f) = 1 := by
    rw [mulVec_transpose,vecMul_eq_sum,← hm,← hv]
    unfold mix
    change (∑ i, w (f i) • A (f i)) = _
    rw [← sum_map univ f (fun i => w i • A i)]
    refine sum_subset (subset_univ _) ?_
    intro i _ hn
    have hu : w i = 0 := by
      by_contra h
      obtain ⟨j,rfl⟩ := hr i h
      exact hn (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
    rw [hu,zero_smul]
  apply cleared_dot _ M.data
  intro i
  rcases eq_or_ne (w i) 0 with h₀|h₀
  · exact ⟨0,by simp [h₀]⟩
  obtain ⟨j,rfl⟩ := hr _ h₀
  have ht : ∀ j, Cleared Pᵀ.det.natAbs ((w ∘ f) j) := by
    apply clear (x:=w ∘ f) Pᵀ (fun i => hw _)
    rw [Matrix.transpose_map,he,ha]
    exact fun _ => ⟨1,by simp⟩
  rw [Matrix.det_transpose] at ht
  exact ht j

end Model

end QGCT.Gap.Cover.Determinants
