module

public import QGCT.Masking.QueryVectorGLPartition

/-!
# Bounding all relative eigenvalues by the maximum block size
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

variable {M : Type*} [DecidableEq M] {g : I → M}

theorem pooled_cap (hp : Partitioned F g) (hk : 2≤k)
    (hc : ∀ a, #(labelClass g a)≤k) :
    EigenCap (1-pooled ℂ g) ((k:ℝ)-1) := by
  intro z x hx he
  by_cases hz : z=1
  · rw [hz,norm_one]
    exact le_sub_iff_add_le.mpr (by norm_num;exact_mod_cast hk)
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at he
  have hv : pooled ℂ g *ᵥ x = (1-z) • x := by
    rw [sub_smul,one_smul,← he,sub_sub_cancel]
  have hh (i) : ∑ j ∈ labelClass g (g i), x j = (1-z)*x i := by
    rw [labelClass,sum_filter]
    simpa [Matrix.mulVec,dotProduct,pooled_apply,ite_mul,eq_comm] using congrFun hv i
  obtain ⟨i,hi⟩ : ∃ i, x i≠0 := by
    by_contra! h
    exact hx (funext h)
  have ht (j) (hj : j ∈ labelClass g (g i)) : x j = x i := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hz))
    rw [← hh j,← hh i,(mem_filter.mp hj).2]
  have he : (#(labelClass g (g i)):ℂ)=1-z := by
    apply mul_right_cancel₀ hi
    rw [← hh i,sum_congr rfl ht,sum_const,nsmul_eq_mul]
  have ha : z = -(((#(labelClass g (g i)):ℝ)-1:ℝ):ℂ) := by
    push_cast
    rw [he]
    ring
  have hs : 1≤(#(labelClass g (g i)):ℝ) := by exact_mod_cast (le_trans (by decide) (hp.2 (g i)))
  rw [ha,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs)]
  gcongr
  exact hc (g i)

omit [DecidableEq I] in
theorem EigenCap.relax {A : Matrix I I ℂ} {q q' : ℝ}
    (ha : EigenCap A q) (hq : q≤q') : EigenCap A q' :=
  fun z x hx he => (ha z x hx he).trans hq

variable [DecidableEq J] {A : GL I ℂ}

theorem LabelSupport.spectral_witness (ha : LabelSupport F G A.val)
    {r : ℕ} (hr : ∀ a, #(labelClass F a)≤r) (hd : 2*r≤Fintype.card I)
    (hk : 2≤k) (ht : Fintype.card I≤k*r) :
    ∃ B : GL I ℂ, Avoids F G B.val ∧ EigenCap (A.inv*B.val) ((k:ℝ)-1) ∧
      (A.val-B.val).rank≤r := by
  obtain ⟨g,hg,hc⟩ := BalancedBlocks.partition (Fin r)
    (by rw [Fintype.card_fin];exact hr)
    (by rw [Fintype.card_fin];exact hd) (by rw [Fintype.card_fin];exact ht)
  obtain ⟨B,hB⟩ := pooled_unit (K:=ℂ) hg
  refine ⟨A*B,?_,?_,?_⟩
  · apply ha.multiply_avoids
    rw [hB]
    exact pooled_off hg
  · rw [Units.val_mul,← mul_assoc,A.inv_val,one_mul,hB]
    exact pooled_cap hg hk hc
  rw [Units.val_mul,hB,mul_sub,mul_one,sub_sub_cancel]
  apply (Matrix.rank_mul_le_right ..).trans
  simpa using (rank_pooled (K:=ℂ) g)


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
