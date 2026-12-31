module

public import QGCT.NameGrowth.Lower
public import QGCT.NameGrowth.Upper
public import QGCT.NameGrowth.Shape

/-!
# Matching the exponential moment with distinct ordered names

The floor in the choice of the number of names is favorable to the
collision bound. The reciprocal log inequality charges the reserved
digits to an additive logarithmic loss, preserving the leading
square-root term.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter
open scoped Topology

namespace QGCT.NameGrowth

lemma power_count {m g r c L : ℕ} (hg : 2*(m+1)^2 ≤ 2^g)
    (hl : 8*((g+1)*(m+1)+r)+c*(m+1) ≤ L) :
    r^m * 2^(g*(m+1)+r) ≤ 2 * m.factorial * (m+1).factorial * number c L := by
  have h : r^m ≤ m.factorial * (r+m).choose m := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (Nat.le_succ r) _).trans (Nat.pow_succ_le_ascFactorial _ _)
  calc
    _ ≤ m.factorial * ((r+m).choose m * 2^(g*(m+1)+r)) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ h
    _ ≤ m.factorial * (2 * (m+1).factorial * number c L) :=
      Nat.mul_le_mul_left _ (lower hg hl)
    _ = _ := by ring

lemma energy_loss {s t r l d : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hts : t ≤ s * √l) (htl : t ≤ √l) (hlarge : l ≤ 16*r)
    (hrest : l ≤ 8*r+d*√l) :
    t * (2 * log t - log r - (log 8 + 2 * log s)) ≤ 2*d := by
  have hlog : 2 * log t - log r - (log 8 + 2 * log s) = log (t^2/(8*s^2*r)) := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hr.ne',
      log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast
    ring
  have hsq := pow_le_pow_left₀ ht.le hts 2
  rw [mul_pow,sq_sqrt hl] at hsq
  have hu : t^2/(8*s^2*r) ≤ l/(8*r) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hsq hr.le]
  rw [hlog]
  calc
    _ ≤ t * (t^2/(8*s^2*r) - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) ht.le
    _ ≤ t * (l/(8*r) - 1) := by gcongr
    _ ≤ t * (d*√l/(8*r)) := by
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
      linarith only [hrest]
    _ ≤ √l * (d*√l/(8*r)) := by gcongr
    _ = d*l/(8*r) := by
      rw [← mul_div_assoc,← mul_assoc,mul_comm (√l),mul_assoc,mul_self_sqrt hl]
    _ ≤ 2*d := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hlarge hd]

/-- We keep the real optimization separate from the integer choices. -/
lemma lower_real (c : ℕ) {l r t d x y : ℝ}
    (hl : 1 ≤ l) (hr : 1 ≤ r) (ht : 1 ≤ t) (hd : 0 ≤ d)
    (hts : t ≤ scale c * √l) (htl : t ≤ √l) (hs : scale c * √l < t+1)
    (hrl : r ≤ l) (hlarge : l ≤ 16*r) (hrest : l ≤ 8*r+d*√l)
    (hx : l ≤ 8*x+(8+(c:ℝ))*t+8)
    (hy : t * log r + x * log 2 - (2*t*log t - 2*t + log r + log t + 2 + log 2) ≤ y) :
    log 2 * l / 8 + 2 * scale c * √l - (2*d + 2*log l + 6) ≤ y := by
  have hp : 0 < t := by linarith
  have hq : 0 < r := by linarith
  have ho : 0 ≤ l := by linarith
  have he := energy_loss (scale_pos _) hp hq hd ho hts htl hlarge hrest
  rw [scale_log] at he
  have hroot : √l ≤ l := (sqrt_le_iff).mpr ⟨ho,by nlinarith only [hl]⟩
  have htlog := log_le_log hp (htl.trans hroot)
  have hrlog := log_le_log hq hrl
  have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hxx := mul_le_mul_of_nonneg_right hx (log_pos (by norm_num : (1:ℝ)<2)).le
  linarith only [he,htlog,hrlog,htwo,hxx,hy,hs]

lemma lower_nat {m g r c L : ℕ} (hg : 2*(m+1)^2 ≤ 2^g)
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hlarge : L ≤ 16*r)
    (hl : 8*((g+1)*(m+1)+r)+c*(m+1) ≤ L)
    (hu : L ≤ 8*((g+1)*(m+1)+r)+c*(m+1)+8)
    (hm : ((m:ℝ)+1) ≤ scale c * √(L:ℝ))
    (hs : scale c * √(L:ℝ) < ((m:ℝ)+1)+1) :
    log 2 * L / 8 + 2 * scale c * √(L:ℝ) -
      (2*((c:ℝ)+8*(g+1)+8)+2*log L+6) ≤ log (number c L) := by
  have hp : (1:ℝ) ≤ L := by exact_mod_cast hL
  have ht := hm.trans (mul_le_of_le_one_left (sqrt_nonneg _) (scale_le_one c))
  have hq : (r:ℝ) ≤ L := by exact_mod_cast (by omega : r ≤ L)
  have hx : (L:ℝ) ≤ 8*(((g+1)*(m+1)+r:ℕ):ℝ) + c*(m+1)+8 := by exact_mod_cast hu
  have hx' : (L:ℝ) ≤ 8*((g*(m+1)+r:ℕ):ℝ) + (8+(c:ℝ))*(m+1)+8 := by
    push_cast at hx ⊢
    linarith only [hx]
  have hrest : (L:ℝ) ≤ 8*r+((c:ℝ)+8*(g+1)+8)*√(L:ℝ) := by
    have hj := mul_le_mul_of_nonneg_left ht (show 0 ≤ (c:ℝ)+8*(g+1)+8 by positivity)
    push_cast at hx
    linarith only [hx,hj,Nat.cast_nonneg (α:=ℝ) m]
  exact lower_real c hp (by exact_mod_cast hr) (by simp) (by positivity) hm ht hs hq
    (by exact_mod_cast hlarge) hrest hx'
    (log_product hr (number_pos c L) (power_count hg hl))

theorem matching (c : ℕ) :
    ∀ᶠ L : ℕ in atTop, log 2 * L / 8 + 2 * scale c * √(L:ℝ) -
      (2*(overhead c L + 8 : ℝ) + 2*log L + 6) ≤ log (number c L) := by
  filter_upwards [chosen c] with L h
  obtain ⟨hL,ht,hr,hl,hu,hlarge⟩ := h
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show rows c L ≠ 0 by omega)
  have hg := rows_guard c L
  have hn := rows_le c L
  have hs := rows_lt c L
  rw [hm] at hg hn hs hl hu
  push_cast at hn hs
  have ha : 8*((guard L+1)*(m+1)+rest c L)+c*(m+1) = 8*rest c L + overhead c L * (m+1) := by
    unfold overhead
    ring
  rw [← ha] at hl hu
  have := lower_nat hg hL hr hlarge hl hu hn hs
  simpa only [overhead,Nat.cast_add,Nat.cast_mul,Nat.cast_one, Nat.cast_ofNat] using this

end QGCT.NameGrowth
