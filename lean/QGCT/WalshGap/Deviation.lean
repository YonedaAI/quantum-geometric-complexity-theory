module

public import QGCT.Frames.Minor

/-!
# A fourth-moment gap for real Walsh transforms in odd dimension

Round both scaled vectors to signs. Every row sum on a sign vector
is even. Its square differs from the size by a nonzero multiple of
four. Summing a weighted square gives a lower bound on the distance
between the rounded vectors, while orthogonality gives an upper
bound from the two diagonal variances.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset

namespace QGCT.WalshGap

open Cslib QGCT.Walsh

variable {d : ℕ}

namespace Deviation

def applyH (x : BitString d → ℝ) (i : BitString d) := ∑ j, kernel false i j * x j

def polarity (a : ℝ) : ℝ := if a < 0 then -1 else 1

def signs (x : BitString d → ℝ) (i : BitString d) := polarity (x i)

theorem sign_sq (a : ℝ) : (polarity a)^2 = 1 := by
  unfold polarity
  split <;> norm_num

theorem orthogonal_sum (x : BitString d → ℝ) :
    (∑ i, (applyH x i)^2) = (2:ℝ)^d * ∑ i, (x i)^2 := by
  simpa only [smul_eq_mul,Real.norm_eq_abs,sq_abs,applyH] using Walsh.energy false univ x

theorem energy_signs (x : BitString d → ℝ) :
    (∑ i, (applyH (signs x) i)^2) = ((2:ℝ)^d)^2 := by
  rw [orthogonal_sum]
  simp only [signs,sign_sq,sum_const,nsmul_eq_mul,Frames.count,mul_one]
  ring

theorem even_signs (hl : 3 ≤ d) (x : BitString d → ℝ) (i : BitString d) :
    ∃ z : ℤ, applyH (signs x) i = 2*z := by
  have hv (j : BitString d) : ∃ z : ℤ, kernel false i j * signs x j = 2*z+1 := by
    have he : (kernel false i j * signs x j)^2 = (1:ℝ)^2 := by
      rw [mul_pow,signs,sign_sq,mul_one,sq,Walsh.unit,one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact ⟨0,by rw [he]; norm_num⟩
    exact ⟨-1,by rw [he]; norm_num⟩
  choose z hz using hv
  have hn : (2:ℝ)^d = 2*2^(d-1) := by
    rw [← pow_succ',show d-1+1=d by omega]
  refine ⟨(∑ j, z j)+2^(d-1),?_⟩
  simp only [applyH,hz,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Frames.count,mul_one]
  push_cast
  rw [hn]
  ring

theorem row_gap (hd : Odd d) (hl : 3 ≤ d) (x : BitString d → ℝ) (i : BitString d) :
    (applyH (signs x) i)^2 - (2:ℝ)^d ≤ -4 ∨
      4 ≤ (applyH (signs x) i)^2 - (2:ℝ)^d := by
  obtain ⟨z,hz⟩ := even_signs hl x i
  have hn : (2:ℝ)^d = 4*2^(d-2) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,show 2+(d-2)=d by omega]
  let k : ℤ := z^2 - 2^(d-2)
  have he : (applyH (signs x) i)^2 - (2:ℝ)^d = 4*k := by
    rw [hz,hn]
    unfold k
    push_cast
    ring
  have hne : k ≠ 0 := by
    intro hk
    rw [hk,Int.cast_zero,mul_zero,hz] at he
    apply (Frames.root_irrational hd).ne_int |2*z|
    rw [← sub_eq_zero.mp he,Real.sqrt_sq_eq_abs]
    push_cast
    rfl
  rw [he]
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact Or.inl (by linarith)
  have hh : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  exact Or.inr (by linarith)

theorem row_distance {s u N : ℝ} (hn : 0 ≤ N) (hu : u^2 = N)
    (hs : s^2 - N ≤ -4 ∨ 4 ≤ s^2 - N) :
    8*N ≤ (N^2-1)*(s-u)^2 + 2*s^2 + 2*N := by
  have h₁ : N*u^2 = N*N := congrArg (N*·) hu
  rcases hs with h|h
  · nlinarith only [sq_nonneg (N*(s-u)+(s+u)),hu,h₁,mul_le_mul_of_nonneg_left h hn]
  nlinarith only [sq_nonneg (N*(s-u)-(s+u)),hu,h₁,mul_le_mul_of_nonneg_left h hn]

theorem distance (hd : Odd d) (hl : 3 ≤ d) (x : BitString d → ℝ)
    (u : BitString d → ℝ) (hu : ∀ i, (u i)^2 = (2:ℝ)^d) :
    4*((2:ℝ)^d)^2 ≤ (((2:ℝ)^d)^2-1) * ∑ i, (applyH (signs x) i-u i)^2 := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    row_distance (by positivity) (hu i) (row_gap hd hl x i))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Frames.count,← mul_sum,energy_signs] at h
  linarith only [h]

def err (x : BitString d → ℝ) (i : BitString d) :=
  signs x i - Real.sqrt ((2:ℝ)^d) * x i

def variance (x : BitString d → ℝ) := ∑ i, ((x i)^2 - 1 / (2:ℝ)^d)^2

theorem point {N : ℝ} (hn : 0 < N) (a : ℝ) :
    (polarity a - Real.sqrt N*a)^2 ≤ N^2*(a^2-1/N)^2 := by
  have hc : 1 ≤ (polarity a + Real.sqrt N*a)^2 := by
    unfold polarity
    split
    · next ha =>
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg N) ha.le,
          sq_nonneg (Real.sqrt N*a)]
    next ha =>
      nlinarith only [mul_nonneg (Real.sqrt_nonneg N) (le_of_not_gt ha),
        sq_nonneg (Real.sqrt N*a)]
  calc
    _ ≤ (polarity a - Real.sqrt N*a)^2 * (polarity a + Real.sqrt N*a)^2 :=
      le_mul_of_one_le_right (sq_nonneg _) hc
    _ = N^2*(a^2-1/N)^2 := by
      rw [←mul_pow,←mul_pow,mul_comm (polarity a - _),←sq_sub_sq,mul_pow,sign_sq,Real.sq_sqrt hn.le,
        mul_sub,mul_one_div_cancel hn.ne']
      ring

theorem close (x : BitString d → ℝ) :
    (∑ i, (err x i)^2) ≤ ((2:ℝ)^d)^2 * variance x := by
  rw [variance,mul_sum]
  exact sum_le_sum (fun i _ => point (by positivity) _)

theorem scale (x : BitString d → ℝ) (i : BitString d) :
    applyH (err x) i = applyH (signs x) i -
      Real.sqrt ((2:ℝ)^d) * applyH x i := by
  simp only [applyH,err,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem travel (x y : BitString d → ℝ)
    (hy : ∀ i, applyH x i = Real.sqrt ((2:ℝ)^d) * y i) :
    (∑ i, (applyH (signs x) i - Real.sqrt ((2:ℝ)^d)*signs y i)^2) ≤
      2*((2:ℝ)^d)^3*(variance x + variance y) := by
  have he (i) : (applyH (signs x) i - Real.sqrt ((2:ℝ)^d)*signs y i)^2 ≤
      2*(applyH (err x) i)^2 + (2*(2:ℝ)^d)*(err y i)^2 := by
    have hs : applyH (signs x) i - Real.sqrt ((2:ℝ)^d)*signs y i =
        applyH (err x) i - Real.sqrt ((2:ℝ)^d)*err y i := by
      rw [scale,hy,err]
      ring
    rw [hs]
    have hu (a b : ℝ) : (a-b)^2 ≤ 2*a^2+2*b^2 := by nlinarith only [sq_nonneg (a+b)]
    refine (hu _ _).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  apply (sum_le_sum (s:=univ) (fun i _ => he i)).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,orthogonal_sum]
  have hx := mul_le_mul_of_nonneg_left (close x) (by positivity : 0 ≤ 2*(2:ℝ)^d)
  have hy' := mul_le_mul_of_nonneg_left (close y) (by positivity : 0 ≤ 2*(2:ℝ)^d)
  linarith only [hx,hy']

theorem same_energy (x y : BitString d → ℝ) (hx : ∑ i, (x i)^2 = 1)
    (hy : ∀ i, applyH x i = Real.sqrt ((2:ℝ)^d) * y i) :
    ∑ i, (y i)^2 = 1 := by
  have he := orthogonal_sum x
  simp only [hy,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^d),←mul_sum,hx] at he
  exact mul_left_cancel₀ (by positivity : (2:ℝ)^d ≠ 0) he

theorem variance_eq (x : BitString d → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    variance x = (∑ i, (x i)^4) - 1 / (2:ℝ)^d := by
  have hev (i : BitString d) : ((x i)^2 - 1 / (2:ℝ)^d)^2 =
      (x i)^4 - (2/((2:ℝ)^d))*(x i)^2 + (1/((2:ℝ)^d))^2 := by ring
  simp only [variance,hev,sum_add_distrib,sum_sub_distrib,←mul_sum,hx,
    sum_const,nsmul_eq_mul,Frames.count]
  field_simp
  ring

theorem scale_gt_one (hl : 3 ≤ d) : 1 < ((2:ℝ)^d)^2 := by
  have hn : 1 < (2:ℝ)^d := one_lt_pow₀ (by norm_num) (by omega)
  nlinarith only [hn]

/-- The subtraction in this denominator retains the square discarded
by the simpler estimate on the sum of the two row magnitudes. -/
theorem lower (hd : Odd d) (hl : 3 ≤ d) (x y : BitString d → ℝ)
    (hy : ∀ i, applyH x i = Real.sqrt ((2:ℝ)^d) * y i) :
    1 / ((2:ℝ)^d * (((2:ℝ)^d)^2 - 1)) ≤ max (variance x) (variance y) := by
  have hn := sub_pos.mpr (scale_gt_one hl)
  have hu (i) : (Real.sqrt ((2:ℝ)^d)*signs y i)^2 = (2:ℝ)^d := by
    rw [mul_pow,Real.sq_sqrt (by positivity),signs,sign_sq,mul_one]
  have h := (distance hd hl x _ hu).trans (mul_le_mul_of_nonneg_left (travel x y hy) hn.le)
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (le_max_left (variance x) (variance y)) (le_max_right (variance x) (variance y)))
    (by positivity : 0 ≤ (((2:ℝ)^d)^2-1) * (2*((2:ℝ)^d)^3))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*((2:ℝ)^d)^2)
  linarith only [h,h₁]

theorem strict_variance (hd : Odd d) (hl : 3 ≤ d) (x y : BitString d → ℝ)
    (hy : ∀ i, applyH x i = Real.sqrt ((2:ℝ)^d) * y i) :
    1 / ((2:ℝ)^d)^3 < max (variance x) (variance y) := by
  refine lt_of_lt_of_le ?_ (lower hd hl x y hy)
  have hn := sub_pos.mpr (scale_gt_one hl)
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith only [show (0:ℝ) < 2^d by positivity]

end Deviation


open Deviation

theorem deviation_strict (hd : Odd d) (hl : 3 ≤ d)
    (x y : BitString d → ℝ) (hx : ∑ i, (x i)^2 = 1)
    (hy : ∀ i, (∑ j, kernel false i j * x j) = Real.sqrt ((2:ℝ)^d) * y i) :
    1 / ((2:ℝ)^d) + 1 / ((2:ℝ)^d)^3 < max (∑ i, (x i)^4) (∑ i, (y i)^4) := by
  have h := strict_variance hd hl x y hy
  rw [variance_eq x hx,variance_eq y (same_energy x y hx hy),lt_max_iff] at h
  rw [lt_max_iff]
  exact h.imp (fun h => by linarith) (fun h => by linarith)

theorem deviation (hd : Odd d) (hl : 3 ≤ d)
    (x y : BitString d → ℝ) (hx : ∑ i, (x i)^2 = 1)
    (hy : ∀ i, (∑ j, kernel false i j * x j) = Real.sqrt ((2:ℝ)^d) * y i) :
    1 / ((2:ℝ)^d) + 1 / ((2:ℝ)^d)^3 ≤ max (∑ i, (x i)^4) (∑ i, (y i)^4) :=
  (deviation_strict hd hl x y hx hy).le

theorem deviation_variance (hd : Odd d) (hl : 3 ≤ d)
    (x y : BitString d → ℝ) (hx : ∑ i, (x i)^2 = 1)
    (hy : ∀ i, (∑ j, kernel false i j * x j) = Real.sqrt ((2:ℝ)^d) * y i) :
    1 / ((2:ℝ)^d)^3 ≤ max (∑ i, ((x i)^2 - 1 / (2:ℝ)^d)^2)
      (∑ i, ((y i)^2 - 1 / (2:ℝ)^d)^2) := by
  have h := deviation hd hl x y hx hy
  change _ ≤ max (variance x) (variance y)
  rw [variance_eq x hx,variance_eq y (same_energy x y hx hy),le_max_iff]
  exact (le_max_iff.mp h).imp (fun h => by linarith) (fun h => by linarith)

end QGCT.WalshGap
