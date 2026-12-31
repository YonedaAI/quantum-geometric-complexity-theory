module

public import QGCT.Ensemble.Necessity

/-!
# Complete uniform closure for settings that accumulate only at zero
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

theorem residual_small (ht : ∀ i, |t i| < 1) (hg : Anchored t g A)
    (hf : AtZero t f A) : AtZero t (star g * f) 1 := by
  intro ε hε
  obtain ⟨r,hr,hf'⟩ := hf _ (half_pos hε)
  obtain ⟨s,hs,hg'⟩ := hg.steady _ (half_pos hε)
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro i hi
  obtain ⟨hi,hj⟩ := lt_min_iff.mp hi
  have hu := unitary_bank ht (word_mem hg.finite) i
  change ‖(g i)ᴴ * f i - 1‖ < ε
  rw [← hu,← mul_sub,norm_mem_unitary_mul _ (adj_unit hu)]
  have he := hg' i hj
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub (f i) A (g i)).trans_lt (by linarith [hf' i hi])

theorem uniform_closure (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) (hs : Sparse t) :
    Uniform t f ↔ (∀ i, (f i)ᴴ * f i = 1) ∧ (∀ i j, t i = t j → f i = f j) ∧
      ∃ A ∈ reach tick (reflect 0), (∀ i, (f i).det = A.det) ∧ AtZero t f A := by
  refine ⟨fun h => ⟨unitary_bank ht h.mem,fun _ _ => together h.mem,h.anchor ht⟩,?_⟩
  rintro ⟨hu,he,A,hA,hd,hz⟩
  obtain ⟨g,hg⟩ := anchor_word ht hA
  have u := unitary_bank ht (word_mem hg.finite)
  have h : Uniform t (star g * f) := by
    apply uniform_identity ht hp hs _ _ (residual_small ht hg hz)
    · intro i
      change Special ((g i)ᴴ * f i)
      exact ⟨combine (by rw [conjTranspose_conjTranspose,other (u i)]) (hu i),
        by rw [det_mul,hd,← hg.determinant i,← det_mul,u,det_one]⟩
    intro i j hij
    change (g i)ᴴ * f i = (g j)ᴴ * f j
    rw [together (word_mem hg.finite) hij,he i j hij]
  have hh : g * (star g * f) = f := by
    funext i
    change g i * ((g i)ᴴ * f i) = f i
    rw [← Matrix.mul_assoc,other (u i),one_mul]
  exact hh ▸ (uniform_word hg.finite).mul ht h

end QGCT.Ensemble
