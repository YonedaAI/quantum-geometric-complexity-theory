module

public import QGCT.Masking.QueryWitnessEmbedding
public import QGCT.Masking.QueryWitnessMinimum

/-!
# One universal experiment with an exact mean loss formula

At each fixed budget and forbidden class one canonical projector is
positive on every individually detectable alternative simultaneously.
Its average rejection probability equals the dimension of the
forbidden feature span divided by the number of features.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical InnerProductSpace

namespace Coherent.Witness

variable {n t : ℕ} {x : BooleanFunction n} {F : Finset (BooleanFunction n)}

def physical (F : Finset (BooleanFunction n)) (t : ℕ) :=
  (space F t).map (embed n t)

theorem physical_dim (F : Finset (BooleanFunction n)) (t : ℕ) :
    Module.finrank ℂ (physical F t) = Module.finrank ℂ (space F t) :=
  (Submodule.equivMapOfInjective _ (embed_injective n t) _).finrank_eq.symm

theorem rejected_iff :
    states n t x ∈ physical F t ↔ ¬ Possible F x t := by
  rw [possible_iff_outside,not_not,physical,Submodule.mem_map]
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  exact (embed_injective n t he) ▸ hy

theorem mean_loss (F : Finset (BooleanFunction n)) (t : ℕ) :
    (#(masks n t):ℝ) * (∑ f, ‖(physical F t).starProjection (states n t f)‖ ^ 2) =
      Module.finrank ℂ (space F t) * (Fintype.card (BooleanFunction n):ℝ) := by
  let K := physical F t
  let b := stdOrthonormalBasis ℂ K
  have he (f) : ‖(physical F t).starProjection (states n t f)‖ ^ 2 =
      ∑ j, ‖inner ℂ (b j : Work n t) (states n t f)‖ ^ 2 := by
    change ‖K.starProjection (states n t f)‖ ^ 2 = _
    rw [Submodule.starProjection_apply,Submodule.norm_coe,← b.sum_sq_norm_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hh (j) : (#(masks n t):ℝ) * (∑ f, ‖inner ℂ (b j : Work n t) (states n t f)‖ ^ 2) =
      Fintype.card (BooleanFunction n) := by
    obtain ⟨v,_,hv⟩ := Submodule.mem_map.mp (show (b j : Work n t) ∈ physical F t from (b j).property)
    have hi := isotropic v
    rw [hv,Submodule.norm_coe,b.orthonormal.1 j,one_pow,mul_one] at hi
    exact hi
  simp only [he]
  rw [sum_comm,mul_sum]
  simp [hh,K,physical_dim]

structure Canonical (F : Finset (BooleanFunction n)) (E : Experiment n t) : Prop where
  universal : ∀ f, 0 < E.accept f ↔ Possible F f t
  loss : (#(masks n t):ℝ) * (∑ f, (1-E.accept f)) =
    Module.finrank ℂ (space F t) * (Fintype.card (BooleanFunction n):ℝ)

theorem canonical (F : Finset (BooleanFunction n)) (t : ℕ) : ∃ E : Experiment n t, Canonical F E := by
  let K := physical F t
  let P : Module.End ℂ (Work n t) := K.starProjection.toLinearMap
  let Q : Module.End ℂ (Work n t) := Kᗮ.starProjection.toLinearMap
  have hp : P.IsSymmetricProjection := K.isSymmetricProjection_starProjection
  have hq : Q.IsSymmetricProjection := Kᗮ.isSymmetricProjection_starProjection
  have hm : IsEffect Q := by
    intro y
    rw [Moments.projection_prob hq]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (Kᗮ.norm_starProjection_apply_le y) 2⟩
  have he : Q = 1 - P := by
    unfold Q
    rw [Submodule.starProjection_orthogonal]
    rfl
  have hv := states_reach n t
  obtain ⟨E,hE⟩ := hv.test hq.isSymmetric hm
  refine ⟨E,fun f => ?_,?_⟩
  · rw [hE,Moments.projection_prob hq,he,LinearMap.sub_apply,one_apply_eq_self,
      sq_pos_iff,norm_ne_zero_iff,sub_ne_zero,ne_comm]
    change K.starProjection (states n t f) ≠ _ ↔ _
    rw [Ne,Submodule.starProjection_eq_self_iff,rejected_iff,not_not]
  simp only [hE,he,prob_compl,hv.norm,one_pow,Moments.projection_prob hp,sub_sub_cancel]
  exact mean_loss F t

end Coherent.Witness

end QGCT.Masking
