module

public import QGCT.Masking.QueryFingerprintEnergy
public import QGCT.Masking.QueryDisjoint

/-!
# Excluding an entire exceptional set by one orthogonal measurement

If every unit vector captures at most 1/D mean squared overlap in a
reachable family of states, the span of any h exceptional states
captures at most h/D. The complementary projector rejects all of
them exactly, with an explicit bound on the uniform average loss.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent

variable {n t D : ℕ} {Z : Type} [Fintype Z] {v : BooleanFunction n → Space n Z}

theorem mean_projection (K : Submodule ℂ (Space n Z))
    (h : ∀ x, D * (∑ f, ‖inner ℂ x (v f)‖ ^ 2) ≤
      Fintype.card (BooleanFunction n) * ‖x‖ ^ 2) :
    D * (∑ f, ‖K.starProjection (v f)‖ ^ 2) ≤
      Module.finrank ℂ K * (Fintype.card (BooleanFunction n):ℝ) := by
  let b := stdOrthonormalBasis ℂ K
  have he (f) : ‖K.starProjection (v f)‖ ^ 2 =
      ∑ j, ‖inner ℂ (b j : Space n Z) (v f)‖ ^ 2 := by
    rw [Submodule.starProjection_apply,Submodule.norm_coe,← b.sum_sq_norm_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hh (j) : D * (∑ f, ‖inner ℂ (b j : Space n Z) (v f)‖ ^ 2) ≤
      Fintype.card (BooleanFunction n) := by
    simpa only [Submodule.norm_coe,b.orthonormal.1 j,one_pow,mul_one] using h (b j)
  simp only [he]
  rw [sum_comm,mul_sum]
  exact (sum_le_sum (s := univ) fun j _ => hh j).trans (by simp)

theorem Reaches.exclude (hv : Reaches (bitOracle Z) t v)
    (h : ∀ x, D * (∑ f, ‖inner ℂ x (v f)‖ ^ 2) ≤
      Fintype.card (BooleanFunction n) * ‖x‖ ^ 2) (F : Finset (BooleanFunction n)) :
    ∃ A : Experiment n t, (∀ f ∈ F, A.accept f = 0) ∧
      D * (∑ f, (1 - A.accept f)) ≤ #F * (Fintype.card (BooleanFunction n):ℝ) := by
  let K := Submodule.span ℂ (Set.range fun f : F => v f)
  let P : Module.End ℂ (Space n Z) := K.starProjection.toLinearMap
  have hp : P.IsSymmetricProjection := K.isSymmetricProjection_starProjection
  have hm : IsEffect P := by
    intro x
    rw [Moments.projection_prob hp]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le x) 2⟩
  have hd : Module.finrank ℂ K ≤ #F :=
    (finrank_range_le_card (R := ℂ) (fun f : F => v f)).trans_eq (Fintype.card_coe F)
  obtain ⟨A,hA⟩ := hv.test (LinearMap.IsSymmetric.one.sub hp.isSymmetric) hm.compl
  have he (f) : A.accept f = 1 - ‖P (v f)‖ ^ 2 := by
    rw [hA,prob_compl,hv.norm,one_pow,Moments.projection_prob hp]
  refine ⟨A,fun f hf => ?_,?_⟩
  · have hx : v f ∈ K := Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩
    have ht : P (v f) = v f := K.starProjection_eq_self_iff.mpr hx
    rw [he,ht,hv.norm,one_pow,sub_self]
  simp only [he,sub_sub_cancel]
  exact (mean_projection K h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))

namespace Fingerprint

theorem exclude {J : Type} [Fintype J] [Nonempty J] (S : J → Finset (BitString n))
    (hi : Function.Injective S) (ht : ∀ j, #(S j) ≤ t) (F : Finset (BooleanFunction n)) :
    ∃ A : Experiment n t, (∀ f ∈ F, A.accept f = 0) ∧
      Fintype.card J * (∑ f, (1 - A.accept f)) ≤ #F * (Fintype.card (BooleanFunction n):ℝ) :=
  (reaches S ht).exclude (overlap hi) F

end Fingerprint
end Coherent

end QGCT.Masking
