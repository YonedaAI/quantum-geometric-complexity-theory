module

public import QGCT.Circle.Exact
public import QGCT.Marked.Scalars

/-!
# Allowing a fixed number of coefficients at the cut

The relation arises on isolating one geometric rate from a mixture.
The correction constants can be arbitrary complex numbers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


variable {n r s q : ℕ}

def fringe {K : Type*} [CommRing K] (z : Fin n → K) (s : ℕ) (c : Fin r → K) :=
  ∑ j, (nodes z).coeff (s+j.val) * c j

def Corrected {K : Type*} [Field K] (z : Fin n → K) (s : ℕ) (a : K) (c : Fin r → K) :=
  a^s * prefixValue z s a⁻¹ = fringe z s c

theorem map_corrected {K F : Type*} [Field K] [Field F] (f : K →+* F)
    {z : Fin n → K} {a : K} {c : Fin r → K} :
    Corrected (f ∘ z) s (f a) (f ∘ c) ↔ Corrected z s a c := by
  unfold Corrected fringe
  rw [← f.injective.eq_iff (a := a^s * _)]
  simp [map_prefix,coeff_nodes]

theorem coefficients {z : Fin n → ℂ} (R : Subring ℂ) (h : ∀ i, z i ∈ R) (j : ℕ) :
    (nodes z).coeff j ∈ R := by
  let y : Fin n → R := fun i => ⟨z i,h i⟩
  have he : R.subtype ∘ y = z := rfl
  rw [← he,← coeff_nodes]
  exact Subtype.property _

theorem project {z : Fin n → ℂ} {a : ℂ} {c : Fin r → ℂ}
    (hz : ∀ i, z i ∈ Marked.Alg) (ha : a ∈ Marked.Alg)
    (f : Marked.Test) (hf : f 1 = 1) (he : Corrected z s a c) :
    Corrected z s a (f ∘ c) := by
  have hp : a^s * prefixValue z s a⁻¹ ∈ Marked.Alg := by
    refine mul_mem (pow_mem ha _) (sum_mem fun i _ => ?_)
    split
    · exact mul_mem (coefficients Marked.Alg.toSubring hz i) (pow_mem (inv_mem ha) _)
    · exact zero_mem _
  have h1 : f (a^s * prefixValue z s a⁻¹) = a^s * prefixValue z s a⁻¹ := by
    simpa only [hf,mul_one] using Marked.test_mul f _ 1 hp
  unfold Corrected fringe at *
  rw [← h1,he,map_sum]
  exact sum_congr rfl fun i _ => Marked.test_mul f _ _ (coefficients Marked.Alg.toSubring hz _)

end QGCT.Circle
