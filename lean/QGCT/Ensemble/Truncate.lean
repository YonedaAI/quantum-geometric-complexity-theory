module

public import QGCT.Ensemble.Uniform

/-!
# Uniform synthesis of targets converging to the identity
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}
variable {r a b : ℝ}
variable {A B : Spin}

def AtZero (t : I → ℝ) (f : I → Spin) (A : Spin) :=
  ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ i, |t i| < r → ‖f i - A‖ < ε

theorem sparse_product (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hs : Sparse t)
    (hu : ∀ i, Special (f i)) (he : ∀ i j, t i = t j → f i = f j)
    (K : Finset I) (hK : ∀ i ∈ K, t i ≠ 0) :
    Uniform t (fun i => if ∃ j ∈ K, t i = t j then f i else 1) := by
  induction K using Finset.induction_on with
  | empty =>
    simp only [notMem_empty,false_and,exists_false,↓reduceIte]
    exact uniform_word ((words t).one_mem)
  | @insert i K _ ih =>
    have h := ih (fun j hj => hK j (mem_insert_of_mem hj))
    by_cases h' : ∃ j ∈ K, t i = t j
    · convert h using 1
      funext k
      obtain ⟨j,hj,hij⟩ := h'
      have hh : (∃ j ∈ insert i K, t k = t j) ↔ ∃ j ∈ K, t k = t j := by
        rw [Finset.exists_mem_insert]
        exact or_iff_right_of_imp (fun hk => ⟨j,hj,hk.trans hij⟩)
      simp only [hh]
    have hu' := uniform_spike ht hp hs (hK i (mem_insert_self _ _)) (hu i)
    convert hu'.mul ht h using 1
    funext k
    simp only [Pi.mul_apply,Finset.exists_mem_insert,spike]
    by_cases hk : t k = t i
    · simp [hk,h',he k i hk]
    simp [hk]

theorem uniform_identity (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hs : Sparse t)
    (hu : ∀ i, Special (f i)) (he : ∀ i j, t i = t j → f i = f j)
    (hz : AtZero t f 1) : Uniform t f := by
  intro ε hε
  obtain ⟨r,hr,hh⟩ := hz _ (half_pos hε)
  obtain ⟨L,hL⟩ := hs r hr
  let K := L.filter (fun i => t i ≠ 0)
  obtain ⟨g,hg,hg'⟩ := sparse_product ht hp hs hu he K (by simp [K]) _ (half_pos hε)
  refine ⟨g,hg,?_⟩
  intro i
  have h := hg' i
  dsimp only at h
  split at h
  · exact h.trans (half_lt_self hε)
  next hn =>
    have hi : |t i| < r := by
      by_contra! hh'
      obtain ⟨j,hj,heq⟩ := hL i hh'
      have hne := abs_pos.mp (hr.trans_le hh')
      exact hn ⟨j,mem_filter.mpr ⟨hj,heq ▸ hne⟩,heq⟩
    have hm := hh i hi
    rw [norm_sub_rev] at hm
    exact (norm_sub_le_norm_sub_add_norm_sub (g i) 1 (f i)).trans_lt (by linarith)

end QGCT.Ensemble
