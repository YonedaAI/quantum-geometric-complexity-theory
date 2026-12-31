module

public import QGCT.NameGrowth.Saddle
public import QGCT.NameGrowth.Raw
public import QGCT.NameGrowth.Units
public import QGCT.NameGrowth.Limits

/-!
# Two distinct corrections to the common rate of one bit in eight

At fixed overhead, the exponential moment and the distinct-name
construction agree up to a logarithmic error in the logarithm.
Exact unit encodings and supports of forced errors have overhead
eleven. The decoder on arbitrary words has overhead one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.SatEntropy QGCT.Quantum.SatRobust
open scoped Topology Classical

namespace QGCT.NameGrowth

theorem number_sharp (c : ℕ) : Sharp c (number c) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 * (c:ℝ) + 72 + 2 * (8 / log 2), by positivity, ?_⟩
  filter_upwards [matching c, eventually_ge_atTop 1] with L hl hL
  have hu := upper c L hL
  have ho := overhead_le c hL
  have hn : 0 ≤ log L := log_nonneg (by exact_mod_cast hL)
  have hp : 0 ≤ (8 / log 2 : ℝ) := by positivity
  have hx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) hn
  have hy := mul_nonneg hp hn
  unfold MainTerm
  rw [abs_le]
  constructor <;> linarith

theorem Sharp.between {c : ℕ} {f g h : ℕ → ℕ} (hf : Sharp c f) (hg : Sharp c g)
    (hp : ∀ L, 0 < f L) (he : ∀ᶠ L in atTop, f L ≤ h L ∧ h L ≤ g L) :
    Sharp c h := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B, add_pos hA hB, ?_⟩
  filter_upwards [he,hf,hg,eventually_ge_atTop 1] with L hle ha hb hL
  have h₀ : 0 < (f L:ℝ) := by exact_mod_cast hp L
  have h₁ : (f L:ℝ) ≤ (h L:ℝ) := by exact_mod_cast hle.1
  have h₂ : (h L:ℝ) ≤ (g L:ℝ) := by exact_mod_cast hle.2
  have ht : 0 ≤ log L + 1 := add_nonneg (log_nonneg (by exact_mod_cast hL)) zero_le_one
  rw [abs_le] at ha hb ⊢
  have hlu := Real.log_le_log h₀ h₁
  have hup := Real.log_le_log (h₀.trans_le h₁) h₂
  constructor <;> linarith [mul_nonneg hA.le ht, mul_nonneg hB.le ht]

theorem raw_sharp : Sharp 1 QGCT.Quantum.SatEntropy.count := by
  apply (number_sharp 1).between (number_sharp 1).shift (number_pos 1)
  filter_upwards [eventually_ge_atTop 2] with L hL
  exact ⟨raw_lower_of_two hL,raw_upper L⟩

theorem unit_sharp : Sharp 11 (fun L => (unitKeys L).card) := by
  apply (number_sharp 11).sandwich (a:=19) (b:=27) (number_pos 11)
  filter_upwards [eventually_ge_atTop 431] with L hL
  exact unit_bracket L hL

theorem positive_sharp : Sharp 11 maximum ∧ Sharp 11 yesCount := by
  constructor <;> apply (number_sharp 11).sandwich (a:=19) (b:=27) (number_pos 11) <;>
    filter_upwards [eventually_ge_atTop 431] with L hL
  · obtain ⟨hl,hm,hu⟩ := yes_bracket L hL
    exact ⟨hl,hm.trans hu⟩
  · obtain ⟨hl,hm,hu⟩ := yes_bracket L hL
    exact ⟨hl.trans (Nat.mul_le_mul_left _ hm),hu⟩

theorem errors_sharp {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (hh : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L) :
    Sharp 11 (fun L => errorWidth (C L) (B L)) ∧
    Sharp 11 (fun L => ((wrong (C L) (B L)).image keys).card) := by
  constructor <;> apply (number_sharp 11).sandwich (a:=19) (b:=27) (number_pos 11) <;>
    filter_upwards [hh,eventually_ge_atTop 431] with L h hL
  · obtain ⟨hl,hm,hu⟩ := error_bracket (C L) (B L) h.1 hL h.2
    exact ⟨hl,hm.trans hu⟩
  · obtain ⟨hl,hm,hu⟩ := error_bracket (C L) (B L) h.1 hL h.2
    exact ⟨hl.trans (Nat.mul_le_mul_left _ hm),hu⟩

theorem strict_correction {a b : ℕ} (h : a < b) : correction b < correction a := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hx : -(b:ℝ) < -(a:ℝ) := neg_lt_neg (by exact_mod_cast h)
  unfold correction scale
  apply div_lt_div_of_pos_right _ hp
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hx hp) (by norm_num))

theorem support_gap :
    0 < correction 1 - correction 11 ∧
    Tendsto (fun L : ℕ => (logb 2 (QGCT.Quantum.SatEntropy.count L) -
      logb 2 (unitKeys L).card) / √(L:ℝ)) atTop (𝓝 (correction 1 - correction 11)) := by
  refine ⟨sub_pos.mpr (strict_correction (by decide)), ?_⟩
  simpa only [←sub_div,sub_sub_sub_cancel_right] using raw_sharp.limit.sub unit_sharp.limit

end QGCT.NameGrowth
