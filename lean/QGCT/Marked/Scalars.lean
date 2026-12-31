module

public import QGCT.Marked.Asymptotic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Testing arbitrary amplitudes over the algebraic numbers

The observation weights do not have to be rational or even algebraic.
All eigenvalues of a finite-order clock are algebraic. This permits
linear scalar tests over the algebraic closure of the rationals.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


abbrev Alg := algebraicClosure ℚ ℂ
abbrev Test := ℂ →ₗ[Alg] ℂ

theorem test_mul (f : Test) (x c : ℂ) (hx : x ∈ Alg) : f (x * c) = x * f c :=
  map_smul f (⟨x,hx⟩ : Alg) c

theorem test_rat (f : Test) (x : ℚ) (c : ℂ) : f ((x : ℂ) * c) = (x : ℂ) * f c := by
  simpa [Algebra.smul_def] using map_rat_smul f x c

theorem tests {I : Type*} [Fintype I] (c : I → ℂ) (hc : ∀ i, c i ≠ 0) :
    ∃ (B : ℕ) (f : I → Test), 0 < B ∧ (∀ i, f i (c i) = (B : ℂ)) ∧
      ∀ i j, IsIntegral ℤ (f i (c j)) := by
  let : Algebra.IsAlgebraic ℤ Alg := Algebra.IsAlgebraic.trans ℤ ℚ Alg
  choose g hg using fun i => Module.Projective.exists_dual_eq_one Alg (hc i)
  obtain ⟨y,hy,hm⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (univ.image (fun ij : I × I => g ij.1 (c ij.2)))
  let f : I → Test := fun i =>
    ((y^2 : ℤ) • (Algebra.linearMap Alg ℂ).comp (g i))
  refine ⟨y.natAbs^2,f,by positivity,fun i => ?_,fun i j => ?_⟩
  · change (y^2 : ℤ) • algebraMap Alg ℂ (g i (c i)) = _
    rw [hg,map_one,zsmul_eq_mul,mul_one]
    have he : y^2 = ((y.natAbs^2 : ℕ) : ℤ) := by rw [Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    rw [he,Int.cast_natCast]
  · have hh := hm (g i (c j)) (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
    have hi : IsIntegral ℤ (y • (y • g i (c j))) := by
      rw [zsmul_eq_mul]
      exact (isIntegral_intCast _).mul hh
    have he := hi.algebraMap (B := ℂ)
    rw [← mul_smul,← pow_two,map_zsmul] at he
    exact he

end QGCT.Marked
