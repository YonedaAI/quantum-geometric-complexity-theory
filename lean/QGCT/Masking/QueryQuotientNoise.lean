module

public import QGCT.Masking.QueryQuotientOrder

/-!
# Independent necessary bounds for the two error scales

Arbitrary sparse ambient edits of a constant table constrain the full
width. Oscillating tables with edits in the quotient constrain the
width of the hidden linear coordinates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

open QGCT.Voting

variable {P S : ℕ → ℕ} {U : ℕ → Set ℕ} {L : Tests N}

theorem unit (f : BooleanFunction n) (xs : Fin d → BitString n) : |normalized f xs| ≤ 1 := by
  rw [normalized,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),div_le_iff₀ (by positivity),one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  simp [abs_prod,sign_abs]

theorem edits (hd : d ≤ t) (hr : Noise.edits f g ≤ r)
    (he : (c+1:ℝ)*2*t*r ≤ ε * 2^n) : Near f g (c+1) d ε := by
  intro xs
  apply (Oscillation.power_difference (unit f xs) (unit g xs) c).trans
  rw [one_pow,mul_one,normalized,normalized,← sub_div,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<2^n),← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans _ he
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc]
  exact (Mixed.raw_edits ..).trans (by gcongr)

theorem zero_size (n : ℕ) : size (Noise.emptyTable n) ≤ 1 :=
  (Circuits.Synthesis.const (s := Circuits.inputs n) false).complexity_le

theorem Keeps.noise (h : Keeps M N r (Reads N U (c+1) e))
    (hu : Cycles.Envelope U) (hn : PolynomiallyBounded N) (hw : Wide N)
    (hh : ∀ j, M j ≤ N j) (he : ∀ᶠ j in atTop, 0 ≤ e j) :
    ∃ H, PolynomiallyBounded H ∧ ∀ᶠ j in atTop, e j * 2^(N j) < H j := by
  obtain ⟨D,hD,hu⟩ := hu
  have ht (j) : Tree (M j) r (Noise.emptyTable (N j)) :=
    Tree.fixed (P := (chart_of_le (hh j)).some) (fun _ _ _ => rfl) _
  obtain ⟨B,hB,hb⟩ := h.restrict.capacity hn
    (show PolynomiallyBounded (fun _ => 1) by fun_prop)
    (he.mono fun j hj => ⟨_,_,zero_size _,ht j,
      fun _ _ _ => by rwa [sub_self,abs_zero]⟩)
  refine ⟨fun j => (c+1)*2*D j*B j,by fun_prop,?_⟩
  filter_upwards [hb,hu,hw.growth hB (by norm_num : (1:ℝ)<2)] with j hj hh hr
  by_contra! hl
  obtain ⟨f,hf,hg⟩ := Noise.ball_price (Noise.emptyTable (N j))
    (show B j ≤ 2^(N j) by exact_mod_cast hr)
  push_cast at hl
  exact hg.not_gt (hj _ _ (zero_size _) ⟨ht j,fun d hd => edits (hh d hd) hf hl⟩)

theorem lift_estimate (hw : 0 ≤ ε) (h : ((r:ℝ)*k)^2 ≤ ε^2*((2:ℝ)^n)^(c+2))
    (hc : Cycles.Close f g (c+1) d ((r:ℝ)*k*Oscillation.scale n c)) :
    Near f g (c+1) d ε := by
  rw [near_iff]
  intro xs
  apply (hc xs).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Sparsify.scale_sq,mul_pow ε,← pow_mul _ (c+1)]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((2:ℝ)^n)^c)).trans
  rw [mul_assoc,← pow_add,show c+2+c = (c+1)*2 by omega]

theorem Restricted.precision (h : Restricted M (Reads M U (c+1) e))
    (hu : Cycles.Envelope U) (hm : PolynomiallyBounded M) (hw : Wide M)
    (he : ∀ᶠ j in atTop, 0 ≤ e j) :
    ∃ H, PolynomiallyBounded H ∧ ∀ᶠ j in atTop, e j^2*((2:ℝ)^(M j))^(c+2) < H j := by
  obtain ⟨D,hD,hu⟩ := hu
  let S j := Oscillation.cost (M j) (D j)
  let W j := Oscillation.weight (M j) (D j) c
  have hs : PolynomiallyBounded S := by
    unfold S Oscillation.cost evalCost stepCost
    fun_prop
  have hW : PolynomiallyBounded W := by unfold W Oscillation.weight Oscillation.mass; fun_prop
  obtain ⟨B,hB,hb⟩ := h.capacity hm hs
    (he.mono fun j hj => by
      obtain ⟨g,hg,_⟩ := Oscillation.reference (M j) (D j)
      exact ⟨g,g,hg,fun _ _ _ => by rwa [sub_self,abs_zero]⟩)
  refine ⟨fun j => (W j * B j)^2,by fun_prop,?_⟩
  have hp : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  filter_upwards [hb,hu,he,hw.growth hB hp] with j hj hh he' hr
  by_contra! hl
  have hx : (B j:ℝ) ≤ Oscillation.scale (M j) 1 := by simpa [Oscillation.scale] using hr
  obtain ⟨f,g,hg,hf,hw'⟩ := Oscillation.lower (D j) c hx
  push_cast at hl
  exact hf.not_gt (hj f g hg fun d hd => lift_estimate he' hl (hw' d (hh d hd)))

end Coherent.Quotients

end QGCT.Masking
