module

public import QGCT.Uniform.Fiber
public import QGCT.Uniform.Blind
import Mathlib.Data.Set.Finite.List

/-!
# Transfer in the Calkin algebra

Any observable lying between the amplified signal and the acceptance
indicator represents the very same element modulo compact operators.
Thus it can replace the indicator against every bounded dynamics, even
those unrelated to the swap construction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter Metric
open scoped Classical

namespace QGCT.Uniform

namespace Reading

theorem compact_of_tail (f g : Reading) (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in cofinite, |f.value x - g.value x| ≤ ε) :
    IsCompactOperator (f.observable - g.observable) := by
  rw [compact_iff]
  apply le_antisymm _ (essential_nonneg _)
  apply le_of_forall_gt
  intro a ha
  let S := {x | ¬ |f.value x - g.value x| ≤ a/2}
  let T := f.observable - g.observable
  let K := (detect S).observable.comp T
  have he := h _ (half_pos ha)
  have hk : K ∈ compactSet := by
    apply finite_rows_compact
    filter_upwards [he] with x hx
    intro v
    simp [K,detect_value,S,hx]
  apply lt_of_le_of_lt (infDist_le_dist_of_mem hk)
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self ha)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos ha).le
  intro v
  rw [← Real.norm_of_nonneg (half_pos ha).le,← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro x
  change ‖T v x - (detect S).observable (T v) x‖ ≤ ‖(a/2) • v x‖
  rw [observable_apply,detect_value,norm_smul,Real.norm_of_nonneg (half_pos ha).le]
  split
  · simp; positivity
  next hn =>
    have hh : |f.value x - g.value x| ≤ a/2 := not_not.mp hn
    have ht : T v x = ((f.value x - g.value x:ℝ):ℂ) * v x := by
      rw [Complex.ofReal_sub,sub_mul]; rfl
    rw [Complex.ofReal_zero,zero_mul,sub_zero,ht,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

def bracket (f : Reading) (T : Operator) :=
  T.comp f.observable - f.observable.comp T

theorem essential_eq (f g : Reading) (T : Operator)
    (h : IsCompactOperator (f.observable-g.observable)) :
    essential (f.bracket T) = essential (g.bracket T) := by
  have he : IsCompactOperator (f.bracket T - g.bracket T) := by
    rw [show f.bracket T - g.bracket T = T.comp (f.observable-g.observable) -
      (f.observable-g.observable).comp T by
      simp only [bracket,ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]; abel]
    exact (h.clm_comp T).sub (h.comp_clm T)
  exact le_antisymm (Cone.essential_sub_le he)
    (Cone.essential_sub_le (by rw [← neg_sub]; exact he.neg))

end Reading

def Calibrated (D : Description) (f : Reading) :=
  ∀ x, D.signal.reading.value x ≤ f.value x ∧ f.value x ≤ (detect D.language).value x

variable {D : Description} {f : Reading}

theorem calibrated_signal (D : Description) : Calibrated D D.signal.reading := by
  intro x
  refine ⟨le_rfl,?_⟩
  rw [detect_value D.language x]
  split
  · exact Reading.hi _ _
  next h => exact (D.rejected h).le

theorem Calibrated.compact (h : Calibrated D f) :
    IsCompactOperator (f.observable - (detect D.language).observable) := by
  apply Reading.compact_of_tail
  intro a ha
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha
  filter_upwards [(List.finite_length_le Bool n).compl_mem_cofinite] with x hx
  obtain ⟨h₁,h₂⟩ := h x
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₂),detect_value D.language x]
  split
  next hm =>
    have hc : 1/((x.length:ℝ)+1) ≤ 1/((n:ℝ)+1) := by
      have : n < x.length := lt_of_not_ge hx
      gcongr
    linarith only [h₁,hn,hc,D.accepted hm]
  next hm => linarith only [ha,f.lo x]

theorem Calibrated.transfer (h : Calibrated D f) (T : Operator) :
    essential (f.bracket T) = essential (Cone.bracket D.language T) :=
  f.essential_eq _ T h.compact

theorem Calibrated.swap (h : Calibrated D f) (e : Pairs) :
    essential (f.commutator e) = essential ((detect D.language).commutator e) :=
  h.transfer (evolution e)

theorem Cycle.transfer (C : Cycle) (h : Calibrated C.verifier f) (U : Universal) :
    P encBits ≠ NP encBits ↔ essential (f.commutator U.pair) = 1 := by
  rw [h.swap,← (calibrated_signal C.verifier).swap]
  exact C.criterion U

theorem Cycle.computable_transfer (C : Cycle) (h : Calibrated C.verifier f) :
    P encBits ≠ NP encBits ↔ ∃ S : Quiet, essential (f.commutator S.pair) = 1 := by
  rw [C.computed]
  refine exists_congr (fun S => ?_)
  change essential (C.verifier.signal.reading.commutator S.pair) = 1 ↔ _
  rw [h.swap,(calibrated_signal C.verifier).swap]

end QGCT.Uniform
