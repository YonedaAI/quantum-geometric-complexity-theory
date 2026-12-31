module

public import QGCT.Masking.QueryVectorGLDerange

/-!
# All positive integral spectral caps including odd-dimensional half-rank optima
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

variable [DecidableEq J] {A : GL I ℂ} {a : J}

theorem LabelSupport.relative_permutation (ha : LabelSupport F G A.val)
    (hmax : Largest F a) (hs : 2*#(labelClass F a)≤Fintype.card I) :
    ∃ σ : Equiv.Perm I, Avoids F G (A*basisPerm ℂ σ).val ∧
      (A.val-(A*basisPerm ℂ σ).val).rank = Fintype.card I ⌈/⌉ 2 := by
  let D := Fintype.card I
  have hn : D ≠ 1 := by
    intro he
    have : Nonempty I := Fintype.card_pos_iff.mp (by change 0<D;omega)
    let i := Classical.choice this
    have hi : 0 < #(labelClass F (F i)) := card_pos.mpr ⟨i,by simp [labelClass]⟩
    have h := hmax (F i)
    unfold D at he
    omega
  obtain ⟨g,hg,_⟩ := BalancedBlocks.partition (F:=F) (Fin (D/2)) (k:=3)
    (by rw [Fintype.card_fin];unfold D;intro j;have := hmax j;omega)
    (by rw [Fintype.card_fin];unfold D;omega)
    (by rw [Fintype.card_fin];change D≤_;omega)
  obtain ⟨σ,hσ,hh⟩ := BalancedBlocks.map_blocks hg
  have hv : Avoids F G (A*basisPerm ℂ σ).val := by
    apply ha.multiply_avoids
    intro x y he
    rw [basisPerm_val,basisMap_apply]
    exact ite_eq_right (fun h => hσ x (by rw [← h,he]))
  refine ⟨σ,hv,le_antisymm ?_ ?_⟩
  · rw [Units.val_mul,basisPerm_val,show A.val-A.val*basisMap ℂ σ =
      A.val*(1-basisMap ℂ σ) by rw [mul_sub,mul_one]]
    apply (Matrix.rank_mul_le_right _ _).trans
    have ht := BalancedBlocks.rank_blocks hg hh
    rw [Fintype.card_fin] at ht
    rw [Nat.ceilDiv_eq_add_pred_div]
    unfold D at ht
    omega
  have hu := copy_unitary (A:=basisPerm ℂ σ)
    (by rw [basisPerm_val];exact preservesCopy_basisMap _)
  have hc : EigenCap (A.inv*(A*basisPerm ℂ σ).val) 1 := by
    rw [Units.val_mul,← mul_assoc,A.inv_val,one_mul]
    exact EigenCap.unitary hu
  have hl := ha.spectral hv hc zero_le_one
  rw [one_add_one_eq_two,mul_comm] at hl
  apply (ceilDiv_le_iff_le_mul (by decide : 0<(2:ℕ))).mpr
  exact_mod_cast hl

theorem LabelSupport.all_integral_minimum (ha : LabelSupport F G A.val)
    (hmax : Largest F a) (hs : 2*#(labelClass F a)≤Fintype.card I)
    (hk : 2≤k) :
    IsLeast (spectralRanks F G A ((k:ℝ)-1))
      (max #(labelClass F a) (Fintype.card I ⌈/⌉ k)) := by
  by_cases ht : 3≤k
  · exact ha.integral_minimum hmax hs hk (Or.inl ht)
  obtain rfl : k=2 := by omega
  norm_num
  have hh : #(labelClass F a) ≤ Fintype.card I ⌈/⌉ 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  rw [max_eq_right hh]
  obtain ⟨σ,hσ,hr⟩ := ha.relative_permutation hmax hs
  refine ⟨⟨_,hσ,?_,hr⟩,?_⟩
  · rw [Units.val_mul,← mul_assoc,A.inv_val,one_mul]
    exact EigenCap.unitary (copy_unitary (A:=basisPerm ℂ σ)
      (by rw [basisPerm_val];exact preservesCopy_basisMap _))
  rintro _ ⟨B,hv,hc,rfl⟩
  have hl := ha.spectral hv hc zero_le_one
  rw [one_add_one_eq_two,mul_comm] at hl
  apply (ceilDiv_le_iff_le_mul (by decide : 0<(2:ℕ))).mpr
  exact_mod_cast hl


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
