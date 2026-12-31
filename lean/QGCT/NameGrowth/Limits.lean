module

public import QGCT.NameGrowth.Shape

/-!
# Stability of the second-order term in variable-set counts

A logarithmic remainder disappears after division by the square root.
Polynomial changes in counts and constant shifts of the budget preserve
the logarithmic remainder itself.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open scoped Topology

namespace QGCT.NameGrowth

def MainTerm (c : ℕ) (L : ℕ) : ℝ :=
  Real.log 2 * L / 8 + 2 * scale c * Real.sqrt L

def Sharp (c : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℕ in atTop,
    |Real.log (f L) - MainTerm c L| ≤ K * (Real.log L + 1)

variable {c a b : ℕ} {f g : ℕ → ℕ}

theorem Sharp.remainder (h : Sharp c f) :
    Tendsto (fun L : ℕ => (log (f L) - MainTerm c L) / √(L:ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,_,he⟩ := h
  have ht : Tendsto (fun L : ℕ => K * (log L + 1) / √(L:ℝ)) atTop (𝓝 0) := by
    have hp := (log_negligible.add (tendsto_const_nhds.div_atTop root_grows
      (a:=(1:ℝ)))).const_mul K
    simpa only [←add_div,←mul_div_assoc,add_zero,mul_zero] using hp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [he] with L hL
  rw [Function.comp_apply,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hL (sqrt_nonneg _)

/-- The second coefficient when the linear term is measured in bits. -/
theorem Sharp.limit (h : Sharp c f) :
    Tendsto (fun L : ℕ => (Real.logb 2 (f L) - L/8) / Real.sqrt L)
      atTop (𝓝 (correction c)) := by
  have hh := (h.remainder.div_const (log 2)).add_const (correction c)
  rw [zero_div,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hr := sqrt_pos.mpr hp
  rw [MainTerm,correction,logb]
  field_simp
  ring

private lemma log_shift_le {L : ℕ} (hL : 2 ≤ L) (ha : a ≤ L) :
    log ((L+a:ℕ):ℝ) ≤ 2 * log L := by
  have hsq : ((L+a:ℕ):ℝ) ≤ (L:ℝ)^2 := by
    exact_mod_cast (show L+a ≤ L^2 by nlinarith)
  have h := log_le_log (by positivity) hsq
  rw [log_pow] at h
  simpa only [Nat.cast_ofNat] using h

private lemma log_factor_le {L M N : ℕ} (hL : 2 ≤ L) (ha : a ≤ L)
    (hm : 0 < M) (hn : 0 < N) (h : M ≤ (L+a)^b * N) :
    log M - log N ≤ 2 * (b:ℝ) * (log L + 1) := by
  have hcast : (M:ℝ) ≤ ((L+a:ℕ):ℝ)^b * N := by exact_mod_cast h
  have hh := log_le_log (by positivity) hcast
  rw [log_mul (by positivity) (by positivity),log_pow] at hh
  have hb := Nat.cast_nonneg (α:=ℝ) b
  linarith only [hh,hb,mul_le_mul_of_nonneg_left (log_shift_le hL ha) hb]

/-- Counts can change by a polynomial factor in either direction, with
the same two main terms and a potentially larger logarithmic remainder. -/
theorem Sharp.polynomial (hf : Sharp c f) (hp : ∀ᶠ L : ℕ in atTop, 0 < f L)
    (h : ∀ᶠ L : ℕ in atTop, f L ≤ (L+a)^b * g L ∧ g L ≤ (L+a)^b * f L) :
    Sharp c g := by
  obtain ⟨K,hK,he⟩ := hf
  refine ⟨K + 2*(b:ℝ),by positivity,?_⟩
  filter_upwards [he,hp,h,eventually_ge_atTop 2,eventually_ge_atTop a] with L he hp h hL ha
  have hg : 0 < g L := by
    by_contra! hn
    have hh := h.1
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hh
    exact hp.not_ge hh
  have hl := log_factor_le hL ha hp hg h.1
  have hu := log_factor_le hL ha hg hp h.2
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2,hl,hu]

theorem Sharp.sandwich (hf : Sharp c f) (hp : ∀ L, 0 < f L)
    (h : ∀ᶠ L : ℕ in atTop, f L ≤ (L+a)^b * g L ∧ g L ≤ f L) :
    Sharp c g := by
  apply hf.polynomial (a:=a) (b:=b) (Eventually.of_forall hp)
  filter_upwards [h,eventually_ge_atTop 1] with L h hL
  have hu : 1 ≤ (L+a)^b := Nat.one_le_pow _ _ (by omega)
  exact ⟨h.1,h.2.trans (Nat.le_mul_of_pos_left _ hu)⟩

lemma MainTerm.nonneg (c L : ℕ) : 0 ≤ MainTerm c L := by
  have hs := scale_pos c
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  unfold MainTerm
  positivity

lemma MainTerm.increment (c L a : ℕ) :
    |MainTerm c (L+a) - MainTerm c L| ≤ MainTerm c a := by
  have h₁ : √(L:ℝ) ≤ √((L:ℝ)+a) := sqrt_le_sqrt (by simp)
  have h₂ : √((L:ℝ)+a) ≤ √(L:ℝ) + √(a:ℝ) := by
    refine (sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [add_sq,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
    linarith only [show 0 ≤ √(L:ℝ) * √(a:ℝ) by positivity]
  have hs : 0 ≤ 2 * scale c := mul_nonneg (by norm_num) (scale_pos c).le
  have hl : 0 ≤ log 2 * (a:ℝ) :=
    mul_nonneg (log_nonneg (by norm_num)) (Nat.cast_nonneg a)
  unfold MainTerm
  rw [Nat.cast_add,abs_of_nonneg]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hs]
  linarith only [hl,mul_le_mul_of_nonneg_left h₁ hs]

/-- Any fixed change of origin in the input budget preserves sharpness. -/
theorem Sharp.shift_add (hf : Sharp c f) (a : ℕ) : Sharp c (fun L => f (L+a)) := by
  obtain ⟨K,hK,he⟩ := hf
  have hd := MainTerm.nonneg c a
  refine ⟨2*K + MainTerm c a,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat a).eventually he,eventually_ge_atTop 2,
    eventually_ge_atTop a] with L he hL ha
  have hp : 0 ≤ log L := log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  refine (abs_sub_le _ (MainTerm c (L+a)) _).trans ?_
  have hh := mul_le_mul_of_nonneg_left (log_shift_le hL ha) hK.le
  linarith only [he,hK,hh,MainTerm.increment c L a,mul_nonneg hd hp]

theorem Sharp.shift (hf : Sharp c f) : Sharp c (fun L => f (L+1)) :=
  hf.shift_add 1

end QGCT.NameGrowth
