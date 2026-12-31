module

public import QGCT.Circle.Residual

/-!
# Corrected truncations for arbitrary complex data

One linear functional over the algebraic numbers is enough to remove
all transcendental entries when the chosen rate is integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Polynomial IntermediateField Filter

variable {n r s q : ℕ} {a : ℂ} {z : Fin n → ℂ} {c : Fin r → ℂ}

theorem short (ha : a ≠ 0) (hr : ‖a‖ < 1) (hz : ∀ i, ‖z i‖ = 1)
    (he : Corrected z s a c) : s ≤ n := by
  by_contra! hn
  have hf : fringe z s c = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by rw [degree_nodes]; omega),zero_mul]
  unfold Corrected at he
  rw [hf] at he
  have hh : (nodes z).eval a⁻¹ = 0 := by
    rw [eval_eq_sum_range' (n := n+1) (by rw [degree_nodes]; omega)]
    apply Eq.trans _ ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha))
    exact sum_congr rfl fun j hj => (ite_eq_left (show j < s from (mem_range.mp hj).trans_le hn)).symm
  rw [nodes,eval_prod] at hh
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hh
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hi
  have h0 : 1 < ‖a⁻¹‖ := by rw [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr ha)]; exact hr
  rw [hi,hz] at h0
  exact lt_irrefl _ h0

theorem robust (ha : a ≠ 0) (hr : ‖a‖ < 1) (c : Fin r → ℂ) :
    ∀ᶠ s : ℕ in atTop, ∀ n, n ≤ 3*s → ∀ z : Fin n → ℂ, Function.Injective z →
      ∀ q : ℕ, 0 < q → (∀ i, z i ^ q = 1) → ¬ Corrected z s a c := by
  by_cases hi : IsIntegral ℤ a
  · have ha' : a ∈ Marked.Alg := mem_algebraicClosure_iff'.mpr hi.tower_top
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one Marked.Alg (one_ne_zero : (1:ℂ) ≠ 0)
    let f : Marked.Test := (Algebra.linearMap Marked.Alg ℂ).comp g
    have hf : f 1 = 1 := by simp [f,hg]
    let S := insert a (Set.range (f ∘ c))
    have : Finite S := ((Set.finite_range (f ∘ c)).insert a).to_subtype
    let K := IntermediateField.adjoin ℚ S
    have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | ⟨j,rfl⟩)
      · exact hi.tower_top
      · exact mem_algebraicClosure_iff'.mp (g (c j)).property)
    let α : K := ⟨a,subset_adjoin ℚ S (Set.mem_insert _ _)⟩
    let y : Fin r → K := fun i => ⟨f (c i),subset_adjoin ℚ S
      (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩
    have hi' : IsIntegral ℤ α := (isIntegral_algebraMap_iff (B := ℂ)).mp hi
    have h0 : α ≠ 0 := fun h => ha (congrArg Subtype.val h)
    obtain ⟨σ,hσ⟩ := expanding hi' h0 K.val hr
    filter_upwards [corrected_bound K α σ hσ y] with s hs
    intro n hn z hz q hq hqz he
    have hu (i) : ‖z i‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hqz i) hq.ne'
    have halg (i) : z i ∈ Marked.Alg :=
      mem_algebraicClosure_iff'.mpr (IsIntegral.of_pow hq (by rw [hqz]; exact isIntegral_one))
    exact hs n (short ha hr hu he) hn z hz q hq hqz (project halg ha' f hf he)
  filter_upwards [nonintegral hi c] with s hs
  exact fun n _ z _ => hs n z

end QGCT.Circle
