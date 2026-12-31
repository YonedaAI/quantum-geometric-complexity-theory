module

public import QGCT.Holography.Slices

/-!
# Two-sided intertwining and the Gram matrix on the encoded subspace
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Holography

open Matrix
open scoped ComplexConjugate ComplexOrder
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {V : E → Matrix A I ℂ} {X Y : Matrix I I ℂ}

theorem inner_inverse (G : Matrix I I ℂ) : ∃ P : Matrix I I ℂ, G * P * G = G := by
  let F := Matrix.toLin' G
  obtain ⟨R,hR⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨P,hP⟩ := R.exists_extend
  refine ⟨Matrix.toLin'.symm P, Matrix.toLin'.injective ?_⟩
  change (G * Matrix.toLin'.symm P * G).mulVecLin = G.mulVecLin
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul]
  have hp : (Matrix.toLin'.symm P).mulVecLin = P := LinearEquiv.apply_symm_apply Matrix.toLin' P
  rw [hp]
  change (F ∘ₗ P) ∘ₗ F = F
  have hh : F ∘ₗ R = F.range.subtype := by
    calc
      F ∘ₗ R = (F.range.subtype ∘ₗ F.rangeRestrict) ∘ₗ R := by
        rw [LinearMap.subtype_comp_rangeRestrict]
      _ = _ := by rw [LinearMap.comp_assoc,hR,LinearMap.comp_id]
  calc
    _ = (F ∘ₗ P) ∘ₗ (F.range.subtype ∘ₗ F.rangeRestrict) := by
      rw [LinearMap.subtype_comp_rangeRestrict]
    _ = F.range.subtype ∘ₗ F.rangeRestrict := by
      have hk : (F ∘ₗ P) ∘ₗ F.range.subtype = F.range.subtype := by
        rw [LinearMap.comp_assoc,hP,hh]
      rw [←LinearMap.comp_assoc,hk]
    _ = F := F.subtype_comp_rangeRestrict

/-- Compression to the support is enough. In particular, no assumption
that the encoding is a square matrix or has independent columns is needed. -/
theorem extend_iff (T : Matrix A I ℂ) (X : Matrix I I ℂ) :
    (∃ B : Matrix A A ℂ, B*T = T*X ∧ Tᴴ*B = X*Tᴴ) ↔
    Tᴴ*T*X = X*(Tᴴ*T) := by
  constructor
  · rintro ⟨B,hb,hb'⟩
    rw [Matrix.mul_assoc,←hb,←Matrix.mul_assoc,hb',Matrix.mul_assoc]
  intro hc
  let G := Tᴴ*T
  change G*X = X*G at hc
  obtain ⟨P,hp⟩ := inner_inverse G
  have hl : T*(X*P*G) = T*X := by
    rw [←sub_eq_zero,←Matrix.mul_sub,←conjTranspose_mul_self_mul_eq_zero T]
    change G * (X*P*G-X) = 0
    rw [Matrix.mul_sub,←Matrix.mul_assoc G (X*P) G,←Matrix.mul_assoc G X P,hc,
      Matrix.mul_assoc X G P,Matrix.mul_assoc,hp,sub_self]
  have hr : (G*P)*Tᴴ = Tᴴ := by
    have hh : (G*P-1) * Tᴴ = 0 := by
      rw [←mul_conjTranspose_mul_self_eq_zero T]
      change (G*P-1)*G = 0
      rw [Matrix.sub_mul,hp,Matrix.one_mul,sub_self]
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hh
  refine ⟨T*(X*P)*Tᴴ,?_,?_⟩
  · rw [Matrix.mul_assoc,Matrix.mul_assoc T]
    exact hl
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc]
  change G*(X*P)*Tᴴ = _
  rw [←Matrix.mul_assoc,hc,Matrix.mul_assoc X G P,Matrix.mul_assoc,hr]
end QGCT.Holography
