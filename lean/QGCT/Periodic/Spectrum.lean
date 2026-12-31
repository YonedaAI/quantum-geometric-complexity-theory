module

public import QGCT.Langlands.ArithmeticCyclotomic
public import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# A common cyclotomic spectrum for finite-power characters

The eigenbasis need not be orthogonal and the matrix need not be unitary.
A rational trace is unchanged by exponents coprime to a return time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Module Matrix IntermediateField

variable {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ}

theorem modes {A : Matrix W W ℂ} (hn : n ≠ 0) (ha : A ^ n = 1) :
    ∃ (b : Basis W ℂ (W → ℂ)) (z : W → ℂ), (∀ i, z i ^ n = 1) ∧
      ∀ i, Module.End.HasEigenvector A.mulVecLin (z i) (b i) := by
  let f : Module.End ℂ (W → ℂ) := A.mulVecLin
  have hf : f ^ n = 1 := by unfold f; rw [← Matrix.mulVecLin_pow,ha,mulVecLin_one]; rfl
  have hs : f.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn) one_ne_zero).squarefree
    rw [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,hf,map_one,sub_self]
  let S := {v | ∃ μ : ℂ, v ∈ f.eigenspace μ}
  have ht : ⊤ ≤ Submodule.span ℂ S := by
    rw [← hs.iSup_eigenspace_eq_top]
    exact iSup_le fun μ v hv => Submodule.subset_span ⟨μ,hv⟩
  let b₀ := Basis.ofSpan ht
  let b := b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ W))
  have hall (i : W) : ∃ μ : ℂ, f.HasEigenvector μ (b i) := by
    have he : b i ∈ S := by
      apply Basis.ofSpan_subset ht
      exact ⟨_,(Basis.reindex_apply _ _ _).symm⟩
    obtain ⟨μ,hμ⟩ := he
    exact ⟨μ,hμ,b.ne_zero i⟩
  choose z hz using hall
  refine ⟨b,z,fun i => ?_,hz⟩
  have he := (hz i).pow_apply n
  rw [hf,one_apply_eq_self] at he
  exact smul_left_injective ℂ (b.ne_zero i) (he.symm.trans (one_smul ℂ _).symm)

theorem spectrum {A : Matrix W W ℂ} (hn : n ≠ 0) (ha : A ^ n = 1) :
    ∃ z : W → ℂ, (∀ i, z i ^ n = 1) ∧ ∀ d : ℕ, (A ^ d).trace = ∑ i, (z i) ^ d := by
  obtain ⟨b,z,hp,hz⟩ := modes hn ha
  refine ⟨z,hp,fun d => ?_⟩
  rw [← Matrix.trace_mulVecLin_eq,Matrix.mulVecLin_pow,LinearMap.trace_eq_matrix_trace ℂ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change LinearMap.toMatrix b b (A.mulVecLin ^ d) i i = z i ^ d
  rw [LinearMap.toMatrix_apply,(hz i).pow_apply]
  simp

theorem coprime_sum {I : Type*} [Fintype I] {z : I → ℂ} {h : ℕ} {c : ℚ}
    (hn : n ≠ 0) (hz : ∀ i, z i ^ n = 1) (hh : Nat.Coprime h n)
    (hc : ∑ i, z i = c) : (∑ i, z i ^ h) = c := by
  let : NeZero n := ⟨hn⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  let K := ℚ⟮ζ⟯
  let : IsCyclotomicExtension {n} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hm (i : I) : z i ∈ K := by
    obtain ⟨j,_,he⟩ := hζ.eq_pow_of_pow_eq_one (hz i)
    rw [← he]
    exact pow_mem (mem_adjoin_simple_self ℚ ζ) j
  let w : I → K := fun i => ⟨z i,hm i⟩
  have hw : ∑ i, w i = c := by
    apply K.val.injective
    rw [map_sum,map_ratCast]
    exact hc
  let irr := Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn)
  let σ := (IsCyclotomicExtension.autEquivPow K irr).symm (ZMod.unitOfCoprime h hh)
  have hσ (i : I) : σ (w i) = w i ^ h := by
    have hi : w i ^ n = 1 := by
      apply K.val.injective
      rw [map_pow,map_one]
      exact hz i
    rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K irr σ hi]
    unfold σ
    rw [MulEquiv.apply_symm_apply]
    change w i ^ (h : ZMod n).val = _
    rw [ZMod.val_natCast]
    nth_rw 2 [← Nat.mod_add_div h n]
    rw [pow_add,pow_mul,hi,one_pow,mul_one]
  have eqn := congrArg σ hw
  rw [map_sum,map_ratCast] at eqn
  simp_rw [hσ] at eqn
  have final := congrArg K.val eqn
  rw [map_sum,map_ratCast] at final
  simp_rw [map_pow] at final
  exact final

end QGCT.Periodic
