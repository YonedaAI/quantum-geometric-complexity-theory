module

public import QGCT.Masking.QueryVectorGLReplication

/-!
# Sharp spectral budgets for avoiding references and arbitrary cyclic label symmetries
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

variable {M : Type*} [Fintype M] [DecidableEq M] [Fintype J]

theorem avoider {τ : Equiv.Perm J} (e : I ≃ J × M)
    (hf : ∀ i, (e i).1 = F i) (he : ∀ i, (e (σ i)).1 = τ (e i).1)
    (hz : ∀ i j, (e (σ i)).2 = (e (σ j)).2 ↔ (e i).2=(e j).2)
    {m : ℕ} (hm : 0<m) (hl : 2*m≤Fintype.card J) :
    ∃ B : GL I ℂ, Stable σ B.val ∧ Avoids F F B.val ∧
      EigenCap B.val ((Fintype.card J:ℝ)/m-1) ∧
      (1-B.val).rank ≤ m*Fintype.card M := by
  obtain ⟨C,hc,hii,hcr,hcd⟩ := constant_diagonal τ hm (by omega)
  let P := replicated e C
  have hi : P*P=P := replicated_sq e hii
  have hs : Stable σ P := replicate_stable e hc he hz
  let a : ℝ := (Fintype.card J:ℝ)/m
  have ha : 2≤a := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<m)).mpr
    exact_mod_cast hl
  have hh : ((a:ℂ) • P)*((a:ℂ) • P) = (a:ℂ) • (a:ℂ) • P := by
    rw [Matrix.smul_mul,Matrix.mul_smul,hi]
  obtain ⟨⟨B,hB⟩,hcap⟩ := scaled_projection hh ha
  refine ⟨B,?_,?_,?_,?_⟩
  · rw [hB]
    exact (stable_one σ).sub (hs.smul _)
  · intro x y h
    rw [hB,Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    have hp (i : I) : P i i = (m:ℂ)/Fintype.card J := by simp [P,replicated,hcd]
    by_cases hy : y=x
    · have hj : 0<Fintype.card J := by omega
      rw [hy,hp,ite_eq_left rfl]
      unfold a
      push_cast
      field_simp
      ring
    have hxy : (e y).2≠(e x).2 := fun ha =>
      hy (e.injective (Prod.ext (by rw [hf,hf,h]) ha))
    simp [hy,P,replicated,hxy]
  · rw [hB]
    exact hcap
  rw [hB,sub_sub_cancel]
  have hr : ((a:ℂ) • P).rank ≤ P.rank := by
    calc
      _ = (((a:ℂ) • P)*P).rank := by rw [Matrix.smul_mul,hi]
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  exact hr.trans (by unfold P;rw [replicated_rank e hii,hcr])

omit [Fintype M] [DecidableEq M] in
theorem spectral_lower {A : GL I ℂ} {B : Matrix I I ℂ}
    (ha : LabelSupport F G A.val) (hb : Avoids F G B)
    {c m : ℕ} (hc : Fintype.card I=Fintype.card J*c)
    (hm : 0<m) (hl : 2*m≤Fintype.card J)
    (hp : EigenCap (A.inv*B) ((Fintype.card J:ℝ)/m-1)) :
    m*c ≤ (A.val-B).rank := by
  have hn : 0<Fintype.card J := by omega
  have hq : (0:ℝ)≤(Fintype.card J:ℝ)/m-1 := by
    apply sub_nonneg.mpr
    rw [le_div_iff₀ (by positivity : (0:ℝ)<m),one_mul]
    exact_mod_cast (show m≤Fintype.card J by omega)
  have ht := ha.spectral hb hp hq
  rw [hc,Nat.cast_mul,add_sub_cancel] at ht
  field_simp at ht
  rw [mul_comm]
  exact_mod_cast ht


end CyclicProjection

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
