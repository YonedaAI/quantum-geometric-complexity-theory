module

public import QGCT.Ensemble.Contraction

/-!
# Every finite word extends continuously to the exceptional setting
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}

theorem word_mem (hf : f ∈ words t) : f ∈ bank t :=
  Submonoid.le_topologicalClosure _ hf

theorem word_star (hf : f ∈ words t) : star f ∈ words t := by
  unfold words at *
  induction hf using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | h
    · rw [show star (clock I) = clock I ^ 5 by
        funext i
        rw [Pi.pow_apply]
        exact inverse_tick]
      exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) _
    obtain rfl := Set.mem_singleton_iff.mp h
    rw [show star (mirrors t) = mirrors t by funext i; exact reflect_self _]
    exact Submonoid.subset_closure (by simp)
  | one => rw [star_one]; exact Submonoid.one_mem _
  | mul x y _ _ hx hy => rw [star_mul]; exact Submonoid.mul_mem _ hy hx

theorem reflect_continuous : Continuous reflect := by
  apply continuous_matrix
  intro a b
  fin_cases a <;> fin_cases b <;> simp [reflect] <;> fun_prop

theorem extension (hf : f ∈ words t) :
    ∃ W : ℝ → Spin, Continuous W ∧ W 0 ∈ reach tick (reflect 0) ∧ ∀ i, f i = W (t i) := by
  unfold words at hf
  induction hf using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | h
    · exact ⟨fun _ => tick,continuous_const,(available _ _).1,fun _ => rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨reflect,reflect_continuous,(available _ _).2,fun _ => rfl⟩
  | one => exact ⟨fun _ => 1,continuous_const,Submonoid.one_mem _,fun _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨X,hX,hx,hx'⟩ := hx
    obtain ⟨Y,hY,hy,hy'⟩ := hy
    exact ⟨fun a => X a * Y a,hX.mul hY,Submonoid.mul_mem _ hx hy,
      fun j => by rw [Pi.mul_apply,hx',hy']⟩

theorem zero_exponent {A : Spin} (ha : A ∈ reach tick (reflect 0)) : A^72 = 1 := by
  obtain ⟨X,hX,rfl⟩ := Submonoid.mem_map.mp (small_edge ha)
  let Y : group U Torsion.zero := ⟨X,hX⟩
  have hp : Y ^ 72 = 1 := by rw [← small.2]; exact pow_card_eq_one'
  have he : X ^ 72 = 1 := congrArg Subtype.val hp
  change X.val ^ 72 = 1
  rw [← Units.val_pow_eq_pow_val,he,Units.val_one]

theorem half_continuous : Continuous half := by
  have hc : Continuous (id : Spin → Spin) := continuous_id
  exact (Complex.continuous_re.comp hc.matrix_trace).div_const 2

end QGCT.Ensemble
