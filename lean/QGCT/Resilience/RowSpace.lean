module

public import QGCT.Resilience.Energy

/-!
# Projection onto the row space of an arbitrary cut
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

/-- A rank-exact row-space projection, including singular and empty cuts. -/
theorem project (T : Matrix A W ℂ) :
    ∃ P : Matrix W W ℂ, Orth P ∧ T*P = T ∧ P.rank = T.rank ∧
      ∃ L : Matrix W A ℂ, P = L * T := by
  obtain ⟨R,hR⟩ := inner_inverse (T*Tᴴ)
  have ht : (T*Tᴴ)*R*T = T := by
    have hr : ((T*Tᴴ)*R-1) * T = 0 := by
      rw [←mul_self_mul_conjTranspose_eq_zero T]
      rw [Matrix.sub_mul,hR,Matrix.one_mul,sub_self]
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hr
  let P := Tᴴ * R * T
  have he : T * P = T := by
    unfold P
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,ht]
  have hp : P * P = P := by
    change Tᴴ*R*T*P = _
    rw [Matrix.mul_assoc,he]
  have hh : P * Pᴴ = Pᴴ := by
    have hg : P * Tᴴ = Tᴴ := by
      have hn : Tᴴ * R * (T*Tᴴ) = Tᴴ := by
        have hr : Tᴴ*(R*(T*Tᴴ)-1) = 0 := by
          rw [←self_mul_conjTranspose_mul_eq_zero T,Matrix.mul_sub,
            ←Matrix.mul_assoc,hR,Matrix.mul_one,sub_self]
        rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,←Matrix.mul_assoc] at hr
      rw [show P = Tᴴ*R*T from rfl,Matrix.mul_assoc,hn]
    change P * (Tᴴ*R*T)ᴴ = _
    rw [conjTranspose_mul,←Matrix.mul_assoc,hg]
  have hstar : Pᴴ = P := by
    have h := congrArg Matrix.conjTranspose hh
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hh] at h
    exact h
  refine ⟨P,⟨hstar,hp⟩,he,le_antisymm (rank_mul_le_right (Tᴴ*R) T) ?_,Tᴴ*R,rfl⟩
  simpa only [he] using rank_mul_le_right T P
end QGCT.Resilience
