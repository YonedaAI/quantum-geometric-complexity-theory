module

public import QGCT.Masking.QuerySparseScale
public import QGCT.Masking.QueryCycleIntegrated

/-!
# The critical powered-moment error for every positive exponent

At order Ω(n/log n), every fixed multiple of N^((c−1)/2) in the
unnormalized powers preserves polynomial circuit size and singleton
price. This includes the endpoint when c is even.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Cycles

variable {U : ℕ → Set ℕ} {T : ℕ → ℕ} {f g : Tables} {c l : ℕ}
    {a b w : ℝ} {e : ℕ → ℝ}

theorem boundary (hc : 0 < c) (ht : Scale T)
    (he : ∀ᶠ n in atTop, 0 ≤ e n ∧ e n^2 ≤ a*((2:ℝ)^n)^(c-1))
    (h : ∀ᶠ n in atTop, Close (f n) (g n) c (2*T n) (e n)) :
    Noise.Comparable f g := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨r,hr⟩ := exists_nat_gt (64*|a| + 1)
  have hr' : 0 < r := by
    exact_mod_cast (show (0:ℝ) < r by linarith only [hr,abs_nonneg a])
  apply (Sparsify.fixed_capacity ht hr' l).close _ h
  filter_upwards [he] with n hn
  refine ⟨hn.1,?_⟩
  have hl : 64*a < (r:ℝ) := by linarith only [hr,le_abs_self a]
  have hh := mul_lt_mul_of_pos_right hl (by positivity : 0 < ((2:ℝ)^n)^l)
  have hm : e n ^ 2 ≤ a * ((2:ℝ)^n)^l := hn.2
  nlinarith only [hm,hh]

theorem boundary_scale (hc : 0 < c) (ht : Scale T) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hp : w^2 ≤ (2:ℝ)^(c-1))
    (h : ∀ᶠ n in atTop, Close (f n) (g n) c (2*T n) (a*w^n)) :
    Noise.Comparable f g := by
  apply boundary (a := a^2) hc ht _ h
  refine Eventually.of_forall fun n => ⟨by positivity,?_⟩
  rw [mul_pow,← pow_mul w,mul_comm n 2,pow_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (sq_nonneg _) hp _).trans_eq (by rw [← pow_mul,← pow_mul,mul_comm])

theorem sufficient_sharp (hc : 0 < c) (hw : 0 ≤ w) (hu : Magnitude.Enough U)
    (hp : w^2 ≤ (2:ℝ)^(c-1)) : Both (Accept U c w) := by
  obtain ⟨r,hr,hm⟩ := Magnitude.enough_iff.mp hu
  rw [both_iff]
  intro f g h
  exact boundary_scale hc hr zero_le_one hw hp ((h.and hm).mono fun n hn => by
    rw [one_mul]
    exact hn.1 _ hn.2)

theorem classify_sharp (hc : 0 < c) (hw : 0 < w) (hu : Envelope U) :
    let ok := Magnitude.Enough U ∧ w^2 ≤ (2:ℝ)^(c-1)
    (Magnitude.Preserves (Accept U c w) size ↔ ok) ∧
      (Magnitude.Preserves (Accept U c w) batchSize ↔ ok) := by
  exact ⟨⟨fun h => required hc hw hu (.inl h),
    fun h => (sufficient_sharp hc hw.le h.1 h.2).1⟩,
    ⟨fun h => required hc hw hu (.inr h),
    fun h => (sufficient_sharp hc hw.le h.1 h.2).2⟩⟩

theorem precision_sharp (hc : 0 < c) (hb : 0 < b) (hu : Envelope U) :
    let ok := Magnitude.Enough U ∧ 2^(c+1) ≤ b^2
    (Magnitude.Preserves (Normalized U c b) size ↔ ok) ∧
      (Magnitude.Preserves (Normalized U c b) batchSize ↔ ok) := by
  rw [normalized_eq,← le_iff hc hb]
  exact classify_sharp hc (by positivity) hu

end Coherent.Cycles

end QGCT.Masking
