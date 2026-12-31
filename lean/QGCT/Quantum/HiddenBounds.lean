module

public import QGCT.Quantum.Singleton

/-!
# Finite-size copy bounds for an unknown marked witness

At conditional error one third, the matching leading coefficient is `log 2 / 2`.
The two inequalities below are nonasymptotic. They follow from the exact minimax
criterion and a bound on the component of the mean orthogonal to the zero state.
-/

@[expose] public section

noncomputable section

open Cslib.Quantum (POVM)

namespace QGCT.Quantum

/-- Length of the component of the mean orthogonal to the zero state. -/
def hiddenSpread (N k : ℕ) : ℝ :=
  Real.sqrt (singletonHeight N k - singletonOverlap N k ^ 2)

lemma hiddenSpread_sq (N k : ℕ) (hn : 0 < N) :
    hiddenSpread N k ^ 2 = singletonHeight N k - singletonOverlap N k ^ 2 := by
  let : NeZero N := ⟨hn.ne'⟩
  have h := residual_sq _ (singletonMean (Fin N) k)
    (copies_unit k (fun _ : Fin N => false))
  rw [singletonMean_norm_sq, inner_reject_singletonMean, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Fintype.card_fin] at h
  exact Real.sq_sqrt (h ▸ sq_nonneg _)

lemma hiddenRisk_third_iff (N k : ℕ) (hn : 0 < N) :
    hiddenRisk N k ≤ 1 / 3 ↔ 2 * singletonOverlap N k ^ 2 ≤ (1 + hiddenSpread N k) ^ 2 := by
  have hs : 0 ≤ hiddenSpread N k := Real.sqrt_nonneg _
  have hh : 0 ≤ singletonHeight N k := by
    linarith only [hiddenSpread_sq N k hn, sq_nonneg (hiddenSpread N k),
      sq_nonneg (singletonOverlap N k)]
  change singletonOverlap N k ^ 2 / (1 + singletonHeight N k + 2 * hiddenSpread N k) ≤ _ ↔ _
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h, hiddenSpread_sq N k hn]

theorem hiddenSpread_le (N k : ℕ) (hn : 2 ≤ N) :
    hiddenSpread N k ≤ 1 / Real.sqrt N := by
  have hn₂ : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : 0 < (N : ℝ) := by linarith
  have hq : (1 - 2 / (N : ℝ)) ^ k ≤ singletonOverlap N k ^ 2 := by
    rw [singletonOverlap, ← pow_mul, mul_comm k 2, pow_mul]
    refine pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_iff₀ hn₀).mpr (by linarith))) ?_ k
    simp only [div_eq_mul_inv, one_mul]
    linarith only [sq_nonneg (N : ℝ)⁻¹]
  have hv : singletonHeight N k - singletonOverlap N k ^ 2 ≤ 1 / (N : ℝ) := by
    rw [singletonHeight, sub_le_iff_le_add, div_le_iff₀ hn₀, add_mul,
      div_mul_cancel₀ _ hn₀.ne']
    linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ (N : ℝ) - 1 by linarith),
      sq_nonneg (singletonOverlap N k)]
  simpa only [hiddenSpread, Real.sqrt_div zero_le_one, Real.sqrt_one] using Real.sqrt_le_sqrt hv

private lemma lower_log_survival (x : ℝ) (hx : 1 < x) :
    -(1 / (x - 1)) ≤ Real.log (1 - 1 / x) := by
  have hx₀ : 0 < x := by linarith
  have h : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_iff₀ hx₀).mpr (by linarith))
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  have he : (1 - 1 / x)⁻¹ - 1 = 1 / (x - 1) := by
    have hx₁ : 0 < x - 1 := by linarith
    field_simp
    ring
  rw [Real.log_inv, he] at hlog
  linarith only [hlog]

/-- Scalar necessary bound for the exact hidden-mark risk. -/
theorem hiddenRisk_necessary (N k : ℕ) (hn : 2 ≤ N) (hr : hiddenRisk N k ≤ 1 / 3) :
    ((N : ℝ) - 1) * (Real.log 2 / 2 - 1 / Real.sqrt N) ≤ k := by
  have hn₁ : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from hn)
  have hn₀ : 0 < (N : ℝ) := by linarith
  have hpos : 0 < 1 - 1 / (N : ℝ) := sub_pos.mpr ((div_lt_iff₀ hn₀).mpr (by linarith))
  have h := (hiddenRisk_third_iff N k (by omega)).mp hr
  have hsp : 0 ≤ hiddenSpread N k := Real.sqrt_nonneg _
  have hro : 0 < singletonOverlap N k := pow_pos hpos _
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, singletonOverlap,
    Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have hls := Real.log_le_sub_one_of_pos (show 0 < 1 + hiddenSpread N k by positivity)
  have hlo := mul_le_mul_of_nonneg_left (lower_log_survival N hn₁) (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_comm, ← le_div_iff₀ (sub_pos.mpr hn₁)]
  rw [mul_neg, ← mul_div_assoc, mul_one] at hlo
  linarith only [hlog, hls, hlo, hiddenSpread_le N k hn]

/-- Scalar sufficient bound for the exact hidden-mark risk. -/
theorem hiddenRisk_sufficient (N k : ℕ) (hn : 0 < N)
    (hk : (N : ℝ) * (Real.log 2 / 2) ≤ k) : hiddenRisk N k ≤ 1 / 3 := by
  have hn₀ : 0 < (N : ℝ) := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hbase : 0 ≤ 1 - 1 / (N : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hn₀).mpr (by linarith))
  have hov : singletonOverlap N k ^ 2 ≤ 1 / 2 := by
    rw [singletonOverlap, ← pow_mul]
    calc
      _ ≤ (Real.exp (-1 / (N : ℝ))) ^ (k * 2) := by
        apply pow_le_pow_left₀ hbase _ _
        rw [neg_div]
        linarith only [Real.add_one_le_exp (-(1 / (N : ℝ)))]
      _ ≤ Real.exp (-Real.log 2) := by
        rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat,
          ← mul_div_assoc, div_le_iff₀ hn₀]
        linarith only [hk]
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  apply (hiddenRisk_third_iff N k hn).mpr
  have hs : 0 ≤ hiddenSpread N k := Real.sqrt_nonneg _
  linarith only [hov, hs, sq_nonneg (hiddenSpread N k)]

/-- A single binary POVM must make at most one-third error on the zero predicate
and on every possible mark. The measurement receives only the copies. -/
def detectsHidden (W : Type*) [Fintype W] [DecidableEq W] (k : ℕ) : Prop :=
  ∃ M : POVM Bool (Fin k → W × Bool),
    1 - M.prob (copies k (fun _ => false)) true ≤ 1 / 3 ∧
      ∀ z, M.prob (copies k (marked z)) true ≤ 1 / 3

variable {W : Type*} [Fintype W] [Nonempty W] [DecidableEq W]

/-- A finite-size lower bound with leading constant `log 2 / 2`. -/
theorem hidden_copy_lower_bound (k : ℕ) (hn : 2 ≤ Fintype.card W) (h : detectsHidden W k) :
    ((Fintype.card W : ℝ) - 1) * (Real.log 2 / 2 - 1 / Real.sqrt (Fintype.card W)) ≤ k :=
  hiddenRisk_necessary _ _ hn ((hidden_singleton_minimax_iff (W := W) k _).mp h)

/-- A single POVM works simultaneously for all marks at the matching leading cost. -/
theorem hidden_copy_upper_bound (k : ℕ)
    (hk : (Fintype.card W : ℝ) * (Real.log 2 / 2) ≤ k) : detectsHidden W k :=
  (hidden_singleton_minimax_iff k _).mpr (hiddenRisk_sufficient _ _ Fintype.card_pos hk)

theorem exists_hidden_copies (W : Type*) [Fintype W] [Nonempty W] [DecidableEq W] :
    ∃ k, detectsHidden W k :=
  ⟨_, hidden_copy_upper_bound _ (Nat.le_ceil _)⟩

/-- The least natural number of copies permitting a simultaneous one-third test. -/
def minimumHiddenCopies (W : Type*) [Fintype W] [Nonempty W] [DecidableEq W] : ℕ := by
  classical
  exact Nat.find (exists_hidden_copies W)

theorem minimumHiddenCopies_spec : detectsHidden W (minimumHiddenCopies W) := by
  classical
  exact Nat.find_spec (exists_hidden_copies W)

theorem minimumHiddenCopies_le {k : ℕ} (h : detectsHidden W k) : minimumHiddenCopies W ≤ k := by
  classical
  exact Nat.find_min' (exists_hidden_copies W) h

open Filter Topology

/-- The exact leading coefficient for arbitrary growing finite witness spaces. -/
theorem minimumHiddenCopies_limit (V : ℕ → Type*) [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] [∀ n, DecidableEq (V n)]
    (hgrow : Tendsto (fun n => Fintype.card (V n)) atTop atTop) :
    Tendsto (fun n => (minimumHiddenCopies (V n) : ℝ) / Fintype.card (V n))
      atTop (𝓝 (Real.log 2 / 2)) := by
  let N (n : ℕ) := (Fintype.card (V n) : ℝ)
  let c := Real.log 2 / 2
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hgrow
  have hpos (n : ℕ) : 0 < N n := by unfold N; exact_mod_cast Fintype.card_pos
  have hi := hN.const_div_atTop 1
  have hs := (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop 1
  have hl : Tendsto (fun n => (1 - 1 / N n) * (c - 1 / Real.sqrt (N n))) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hi).mul
      ((tendsto_const_nhds (x := c)).sub hs)
  have hu : Tendsto (fun n => c + 1 / N n) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add hi
  apply hl.squeeze' hu
  · filter_upwards [hgrow.eventually (eventually_ge_atTop 2)] with n hn
    have h := hidden_copy_lower_bound _ hn (minimumHiddenCopies_spec (W := V n))
    rw [le_div_iff₀ (hpos n), mul_right_comm, sub_mul, one_mul, div_mul_cancel₀ _ (hpos n).ne']
    exact h
  · filter_upwards with n
    have hc : 0 ≤ c := by
      unfold c
      exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    have h : minimumHiddenCopies (V n) ≤ ⌈N n * c⌉₊ :=
      minimumHiddenCopies_le (hidden_copy_upper_bound _ (Nat.le_ceil _))
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    have hh := Nat.ceil_lt_add_one (mul_nonneg (hpos n).le hc)
    rw [div_le_iff₀ (hpos n), add_mul, div_mul_cancel₀ _ (hpos n).ne', mul_comm c]
    exact h'.trans hh.le

/-- In particular the optimal number of copies is asymptotic to
`(log 2 / 2)·2^m` for hidden `m`-bit marks. -/
theorem bitstring_minimumHiddenCopies_limit :
    Tendsto (fun m => (minimumHiddenCopies (Fin m → Bool) : ℝ) / 2 ^ m)
      atTop (𝓝 (Real.log 2 / 2)) := by
  have h : Tendsto (fun m => Fintype.card (Fin m → Bool)) atTop atTop := by
    simpa [Fintype.card_fun] using tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by decide)
  simpa [Fintype.card_fun] using minimumHiddenCopies_limit (fun m => Fin m → Bool) h

end QGCT.Quantum
