module

public import QGCT.Masking.QueryVectorGLSigns

/-!
# Gram identity for a partial sign table copied over the fibers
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

namespace SignTable

variable {M : Type*} [Fintype M] [DecidableEq M] [Fintype J]
    (χ : SignTable J) (e : I ≃ J × M) (S : Finset J)

/-- One sign row per selected frequency in each internal coordinate. -/
def wave : Matrix I (M × S) ℂ :=
  Matrix.of fun x t => if (e x).2 = t.1 then χ.entry t.2 (e x).1 else 0

omit [DecidableEq I] in
theorem wave_gram :
    (χ.wave e S)ᵀ * χ.wave e S = (Fintype.card J : ℂ) • 1 := by
  ext ⟨u,t⟩ ⟨v,s⟩
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
  let φ := fun x : J × M => (if x.2 = u then χ.entry t x.1 else 0) *
    (if x.2 = v then χ.entry s x.1 else 0)
  change ∑ i, φ (e i) = _
  rw [Equiv.sum_comp e φ,Fintype.sum_prod_type]
  by_cases h : u=v
  · subst v
    by_cases ht : t=s
    · subst s;simp [φ,ite_mul,mul_ite,χ.gram]
    simp [φ,ite_mul,mul_ite,χ.gram,ht,show (t:J) ≠ s from fun h => ht (Subtype.ext h)]
  simp [φ,ite_mul,mul_ite,h,Ne.symm h]

def projected : Matrix I I ℂ := (S.card : ℂ)⁻¹ • (χ.wave e S * (χ.wave e S)ᵀ)

omit [DecidableEq I] in
theorem rank_projected :
    (χ.projected e S).rank ≤ Fintype.card M * S.card := by
  rw [projected,← Matrix.mul_smul]
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa using Matrix.rank_le_card_width (χ.wave e S)

omit [DecidableEq I] in
theorem projected_sq :
    χ.projected e S * χ.projected e S =
      ((Fintype.card J : ℂ) / S.card) • χ.projected e S := by
  unfold projected
  rw [Matrix.smul_mul, Matrix.mul_smul,Matrix.mul_assoc,← Matrix.mul_assoc (χ.wave e S)ᵀ,
    χ.wave_gram,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  simp only [smul_smul,div_eq_mul_inv,mul_comm]

omit [Fintype I] [DecidableEq I] in
theorem projected_apply (y x : I) :
    χ.projected e S y x = if (e y).2 = (e x).2 then (S.card:ℂ)⁻¹ *
      ∑ t ∈ S, χ.entry t (e y).1 * χ.entry t (e x).1 else 0 := by
  rw [projected,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h : (e y).2=(e x).2
  · rw [ite_eq_left h,← S.sum_attach]
    simp [wave,h,ite_mul,mul_ite,Finset.univ_eq_attach]
  simp [wave,ite_mul,mul_ite,h]

omit [Fintype I] in
theorem projected_off (he : ∀ x, (e x).1=F x) (hs : 0<S.card) :
    Avoids F F (1 - χ.projected e S) := by
  intro x y h
  rw [Matrix.sub_apply,Matrix.one_apply,χ.projected_apply,he,he,h]
  by_cases hy : (e y).2=(e x).2
  · have hh : y=x := e.injective (Prod.ext (by rw [he,he,h]) hy)
    simp [hh,χ.sq,show (S.card:ℂ)≠0 from by positivity]
  simp [hy,show y≠x from fun h => hy (by rw [h])]

end SignTable


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
