module

public import QGCT.Masking.QueryVectorGLCyclic

/-!
# Subprojections of every rank in a cyclic centralizer
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

namespace CyclicProjection

variable {σ : Equiv.Perm I} {P A B : Matrix I I ℂ}

omit [DecidableEq I] in
theorem Stable.singleton (hP : Stable σ P) (hi : P*P=P) (ht : P.trace ≠ 0) :
    ∃ C : Matrix I I ℂ, Stable σ C ∧ C*C=C ∧ P*C=C ∧ C*P=C ∧ C.trace=1 := by
  obtain ⟨x,hx,hpx,z,hz,hs⟩ := hP.line hi ht
  let S := univ.filter fun i => x i ≠ 0
  have hn : 0<S.card := by
    apply card_pos.mpr
    by_contra! he
    exact hx (funext fun i => by simpa [S] using (show i ∉ S from by simp [he]))
  let y := fun i => (x i)⁻¹ / (S.card:ℂ)
  have he : y ⬝ᵥ x = 1 := by
    have hh (i : I) : y i * x i = if x i ≠ 0 then (S.card:ℂ)⁻¹ else 0 := by
      by_cases hi : x i = 0
      · simp [hi]
      simp [hi,y,div_mul_eq_mul_div,one_div]
    rw [dotProduct]
    simp only [hh,← sum_filter]
    change ∑ _i ∈ S, (S.card:ℂ)⁻¹ = _
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  let D := Matrix.vecMulVec x y
  have hd : Stable σ D := by
    intro i j
    simp only [D,Matrix.vecMulVec_apply,y,hs,mul_inv]
    rw [← mul_div_assoc,← mul_div_assoc]
    field_simp
  have hh : D*D=D := by
    unfold D
    rw [Matrix.vecMulVec_mul_vecMulVec,he,one_smul]
  have hp : P*D=D := by unfold D;rw [Matrix.mul_vecMulVec,hpx]
  refine ⟨D*P,hd.mul hP,?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc P,hp,← mul_assoc,hh]
  · rw [← mul_assoc,hp]
  · rw [mul_assoc,hi]
  rw [Matrix.trace_mul_comm,hp,Matrix.trace_vecMulVec,dotProduct_comm,he]

omit [DecidableEq I] in
theorem Stable.subprojection (hP : Stable σ P) (hi : P*P=P) {r s : ℕ}
    (ht : P.trace=((r+s:ℕ):ℂ)) :
    ∃ C : Matrix I I ℂ, Stable σ C ∧ C*C=C ∧ P*C=C ∧ C*P=C ∧ C.trace=(r:ℂ) := by
  induction s generalizing P with
  | zero => exact ⟨_,hP,hi,hi,hi,by simpa using ht⟩
  | succ s ih =>
    obtain ⟨A,ha,hii,hpa,hap,hat⟩ := hP.singleton hi (by rw [ht];positivity)
    have hp : (P-A)*(P-A)=P-A := by
      rw [sub_mul,mul_sub,mul_sub,hi,hpa,hap,hii,sub_self,sub_zero]
    have hpp : P*(P-A)=P-A := by rw [mul_sub,hi,hpa]
    have hpp' : (P-A)*P=P-A := by rw [sub_mul,hi,hap]
    have hh : (P-A).trace=((r+s:ℕ):ℂ) := by rw [Matrix.trace_sub,ht,hat];push_cast;ring
    obtain ⟨C,hc,hj,hpc,hcp,hct⟩ := ih (hP.sub ha) hp hh
    refine ⟨_,hc,hj,?_,?_,hct⟩
    · calc
        P*C = P*((P-A)*C) := by rw [hpc]
        _ = C := by rw [← mul_assoc,hpp,hpc]
    calc
      C*P = (C*(P-A))*P := by rw [hcp]
      _ = C := by rw [mul_assoc,hpp',hcp]


end CyclicProjection

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
