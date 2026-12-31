module

public import QGCT.Resilience.Observable

/-!
# An exact rate and price law for approximate reconstruction of sign products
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

open TensorPricing GeometricComplexity
variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] {D : Type*} [PseudoMetricSpace D]
  {F : J → L → Bool} {U : Finset J} {ε : ℝ}

theorem price (hu : DistinctOn F U) (he : 0 ≤ ε) (x y : D) :
    IsLeast (budget x y (fun j => Phase.matrix (F j)) U ε)
      (dist x y * bits (demand ε (Fintype.card L))) := by
  constructor
  · obtain ⟨g,hg,B,hB⟩ := attain hu he
    refine ⟨_,L,inferInstance,inferInstance,record g,B,encodes_record g,?_,?_⟩
    · rwa [experiment_eq]
    have ht := (optimal_networkPrice x y (cut (record g))).1
    rwa [twoSitePrice,rank_record hg,Fintype.card_fin] at ht
  rintro q ⟨A,E,ia,ie,V,B,hv,hB,hq⟩
  rw [experiment_eq] at hB
  have hr := bits_mono (demand_pos _ _) (necessary hv hu hB)
  exact (mul_le_mul_of_nonneg_left hr dist_nonneg).trans ((optimal_networkPrice x y _).2 hq)

theorem no_signal (U : Finset J) (he : 0 ≤ ε) (x y : D) :
    IsLeast (budget x y (fun _ => (1 : Matrix L L ℂ)) U ε) 0 := by
  let g : L → Unit := fun _ => ()
  let V := record g
  have hg : Function.Surjective g := fun _ => ⟨Classical.arbitrary L,rfl⟩
  constructor
  · refine ⟨Unit,L,inferInstance,inferInstance,V,fun _ => 1,encodes_record g,?_,?_⟩
    · have hw (w : List J) : wordOperator (fun _ => (1 : Matrix L L ℂ)) w = 1 := by
        induction w <;> simp_all only [wordOperator_nil,wordOperator_cons,one_mul]
      simp [experiment,hw,hs]
      exact mul_nonneg he (Nat.cast_nonneg _)
    have ht := (optimal_networkPrice x y (cut (record g))).1
    rwa [twoSitePrice,rank_record hg,Fintype.card_unit,bits_one,mul_zero] at ht
  rintro q ⟨A,E,ia,ie,W,B,hv,_,hq⟩
  refine le_trans ?_ ((optimal_networkPrice x y _).2 hq)
  have hb := bits_mono Nat.one_pos (pos_rank hv)
  rw [bits_one] at hb
  exact mul_nonneg dist_nonneg hb
end QGCT.Resilience
