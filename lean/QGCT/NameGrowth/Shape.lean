module

public import QGCT.NameGrowth.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Choosing the number of distinct variables

The number of names grows as the square root of the bit budget.
Reserving logarithmically many digits per name makes repeated names
rare. The logarithmic estimate absorbs this reservation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open scoped Topology

namespace QGCT.NameGrowth

lemma scale_le_one (c : ℕ) : scale c ≤ 1 := by
  have h : exp (-(c:ℝ) * log 2 / 16) ≤ 1 :=
    exp_le_one_iff.mpr (by
      rw [neg_mul,neg_div]
      have := log_pos (by norm_num : (1:ℝ) < 2)
      exact neg_nonpos.mpr (by positivity))
  unfold scale
  linarith

lemma scale_log (c : ℕ) : log 8 + 2 * log (scale c) = -(1+(c:ℝ)/8) * log 2 := by
  rw [scale,log_div (exp_ne_zero _) (by norm_num),log_exp,
    show (8:ℝ) = 2^3 by norm_num, show (4:ℝ) = 2^2 by norm_num,log_pow,log_pow]
  push_cast
  ring

lemma bits_le {n : ℕ} (hn : 1 ≤ n) : (n.size:ℝ) ≤ log n / log 2 + 1 := by
  have hh : 2^(n.size-1) ≤ n := Nat.lt_size.mp
    (by have := Nat.size_pos.mpr (show 0 < n by omega); omega)
  have hp : (2:ℝ)^(n.size-1) ≤ n := by exact_mod_cast hh
  have hb : 1 ≤ n.size := Nat.size_pos.mpr hn
  have h := log_le_log (by positivity) hp
  rw [log_pow,Nat.cast_sub hb,Nat.cast_one] at h
  exact sub_le_iff_le_add.mp
    ((le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr h)

/-- Number of payload bits reserved before distributing the remaining bits. -/
def guard (L : ℕ) := L.size + 1
def overhead (c L : ℕ) := c + 8*(guard L+1)
def rows (c L : ℕ) := ⌊scale c * √(L:ℝ)⌋₊
def rest (c L : ℕ) := (L - overhead c L * rows c L) / 8

lemma rows_le (c L : ℕ) : (rows c L : ℝ) ≤ scale c * √(L:ℝ) :=
  Nat.floor_le (mul_nonneg (scale_pos _).le (sqrt_nonneg _))

lemma rows_lt (c L : ℕ) : scale c * √(L:ℝ) < rows c L + 1 :=
  Nat.lt_floor_add_one _

lemma rows_sqrt (c L : ℕ) : (rows c L : ℝ) ≤ √(L:ℝ) :=
  (rows_le c L).trans (mul_le_of_le_one_left (sqrt_nonneg _) (scale_le_one c))

lemma rows_sq (c L : ℕ) : (rows c L)^2 ≤ L := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (rows_sqrt c L) 2
  rw [sq_sqrt (Nat.cast_nonneg _)] at h
  exact_mod_cast h

lemma rows_guard (c L : ℕ) : 2 * (rows c L)^2 ≤ 2^guard L := by
  rw [guard,pow_succ,mul_comm]
  exact Nat.mul_le_mul_right _ ((rows_sq c L).trans (Nat.lt_size_self L).le)

lemma overhead_le (c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (overhead c L : ℝ) + 8 ≤ (c:ℝ) + 32 + (8/log 2) * log L := by
  have h := bits_le hL
  unfold overhead guard
  push_cast
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

lemma root_grows : Tendsto (fun L : ℕ => √(L:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma log_negligible : Tendsto (fun L : ℕ => log L / √(L:ℝ)) atTop (𝓝 0) := by
  simp_rw [sqrt_eq_rpow]
  exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

lemma overhead_small (c : ℕ) :
    ∀ᶠ L : ℕ in atTop, 2*((overhead c L:ℝ)+8) ≤ √(L:ℝ) := by
  have ht : Tendsto (fun L : ℕ => ((c:ℝ)+32)/√(L:ℝ) + (8/log 2)*(log L/√(L:ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop root_grows
      (a:=((c:ℝ)+32))).add (log_negligible.const_mul (8/log 2))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with L hL hs
  have hh := overhead_le c hL
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  simp only [← mul_div_assoc,← add_div] at hs
  have := (div_lt_iff₀ (sqrt_pos.mpr hl)).mp hs
  linarith only [hh,this]

lemma chosen (c : ℕ) : ∀ᶠ L : ℕ in atTop,
    1 ≤ L ∧ 1 ≤ rows c L ∧ 1 ≤ rest c L ∧
    8*rest c L + overhead c L * rows c L ≤ L ∧
    L ≤ 8*rest c L + overhead c L * rows c L + 8 ∧ L ≤ 16*rest c L := by
  have hh := Tendsto.const_mul_atTop (scale_pos c) root_grows
  filter_upwards [eventually_ge_atTop 1,overhead_small c,
    hh.eventually (eventually_ge_atTop 1)] with L hl hs ht
  have hr : 1 ≤ rows c L := Nat.le_floor (by simpa using ht)
  have hu : 2*(overhead c L * rows c L + 8) ≤ L := by
    have h := mul_le_mul hs (rows_sqrt c L) (Nat.cast_nonneg _) (sqrt_nonneg _)
    rw [mul_self_sqrt (Nat.cast_nonneg _)] at h
    have hk : (1:ℝ) ≤ rows c L := by exact_mod_cast hr
    have : 2*((overhead c L:ℝ)*rows c L+8) ≤ L := by nlinarith only [h,hk]
    exact_mod_cast this
  refine ⟨hl,hr,?_⟩
  unfold rest
  omega

end QGCT.NameGrowth
