module

public import QGCT.Uniform.Propagation

/-!
# Contractive extraction of the off-diagonal blocks of a projection

The sign reflection gives a norm-one extraction on bounded operators
which preserves compactness. The same estimate holds in essential norm.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Filter Metric
open scoped Classical

namespace QGCT.Uniform

theorem ket_ext {T S : Operator} (h : ∀ x y, T (ket x) y = S (ket x) y) :
    T = S := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro x
  apply ContinuousLinearMap.ext
  intro c
  have he : (lp.single 2 x c : Hilbert) = c • ket x := by simp [ket,← lp.single_smul]
  have he' : T (ket x) = S (ket x) := lp.ext (funext (h x))
  change T (lp.single 2 x c) = S (lp.single 2 x c)
  rw [he,map_smul,map_smul,he']

namespace Cone

variable (A : Set Word) (T : Operator)

def sign : Operator := ContinuousLinearMap.id ℂ Hilbert - (2:ℂ) • (detect A).observable

theorem sign_apply (v : Hilbert) (x : Word) :
    sign A v x = if x ∈ A then -v x else v x := by
  change v x - (2:ℂ) * (detect A).observable v x = _
  rw [Reading.observable_apply,detect_value]
  split <;> simp
  ring

theorem sign_norm (v : Hilbert) : ‖sign A v‖ = ‖v‖ := by
  have h (x) : ‖sign A v x‖ = ‖v x‖ := by rw [sign_apply]; split <;> simp
  exact le_antisymm (lp.norm_mono (by norm_num) (fun i => (h i).le))
    (lp.norm_mono (by norm_num) (fun i => (h i).ge))

theorem sign_ket (x : Word) : sign A (ket x) = if x ∈ A then -ket x else ket x := by
  apply lp.ext
  funext y
  rw [sign_apply]
  by_cases h : y = x
  · subst y
    split <;> rfl
  have hz : ket x y = 0 := by simp [ket,lp.single_apply,h]
  split <;> split <;> simp [hz]

def cross : Operator := (1/2:ℂ) • (T - (sign A).comp (T.comp (sign A)))

theorem cross_strict : ‖cross A T‖ ≤ ‖T‖ := by
  have hu : ‖(sign A).comp (T.comp (sign A))‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖sign A (T (sign A v))‖ ≤ _
    rw [sign_norm]
    exact (T.le_opNorm _).trans_eq (congrArg (‖T‖ * ·) (sign_norm A v))
  rw [cross,norm_smul]
  norm_num
  linarith only [hu,norm_sub_le T ((sign A).comp (T.comp (sign A)))]

theorem cross_sub (K : Operator) : cross A (T-K) = cross A T - cross A K := by
  simp only [cross,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,smul_sub]
  abel

theorem cross_compact (h : IsCompactOperator T) : IsCompactOperator (cross A T) :=
  (h.sub ((h.comp_clm (sign A)).clm_comp (sign A))).smul (1/2:ℂ)

theorem cross_essential : essential (cross A T) ≤ essential T := by
  by_contra! hh
  obtain ⟨K,hk,hK⟩ := (infDist_lt_iff ⟨_,zero_compact⟩).mp hh
  have he : essential (cross A T) ≤ dist (cross A T) (cross A K) :=
    infDist_le_dist_of_mem (show cross A K ∈ compactSet from cross_compact A K hk)
  rw [dist_eq_norm,← cross_sub] at he
  rw [dist_eq_norm] at hK
  exact (le_trans he (cross_strict A _)).not_gt hK

theorem cross_entry (x y : Word) :
    cross A T (ket x) y = if (x ∈ A ↔ y ∈ A) then 0 else T (ket x) y := by
  change (1/2:ℂ) * (T (ket x) y - sign A (T (sign A (ket x))) y) = _
  rw [sign_apply,sign_ket]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [hx,hy] <;> ring

end Cone
end QGCT.Uniform
