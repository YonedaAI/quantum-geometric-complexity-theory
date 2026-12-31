module

public import QGCT.Catalog.SATCoinClass

/-!
# Rectangle bias and acceptance powers

The unweighted inner-product test has both signs in abundance.
The discrepancy estimate below will also be used on intersections
of rectangles under repeated independent acceptance tests.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Witness

open Parity

variable {r j a g q : ℕ}

def Rect (A : Finset (Point d)) :=
  ∀ x ∈ A, ∀ y ∈ A, (x.1,y.2) ∈ A

def sign (z : Point d) := score (fun _ => true) z

def yes (z : Point d) : ℝ := if Parity.target z then 1 else 0

theorem sign_eq (z : Point d) : sign z = if Parity.target z then 1 else -1 := by
  rw [sign,score_eq]
  cases Parity.target z <;> simp

theorem rect_univ (d : ℕ) : Rect (univ : Finset (Point d)) :=
  fun _ _ _ _ => mem_univ _

theorem base {A : Finset (Point d)} (hA : Rect A) (ha : 2*a ≤ d) :
    |∑ z ∈ A, sign z| ≤ population d / 2^a := by
  have hs : (∑ z ∈ A, sign z)^2 ≤ (A.card : ℝ)*2^d :=
    bias (v := true) hA (fun _ _ => rfl)
  have hn := population_pos d
  have hc : (A.card : ℝ) ≤ population d := Nat.cast_le.mpr (card_le_univ _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine hs.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul]
  calc
    _ ≤ population d * 2^d * 2^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = _ := by rw [population_eq]; ring

theorem many (hd : 2 ≤ d) : population d ≤ 4*∑ z : Point d, yes z := by
  have hu := (abs_le.mp (base (rect_univ d) (a := 1) hd)).1
  have he (z : Point d) : sign z = 2*yes z-1 := by
    rw [sign_eq,yes]
    cases Parity.target z <;> norm_num
  simp only [he,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_one,population,pow_one] at hu
  unfold population
  linarith

theorem power_mean {I : Type} [Fintype I] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : (Fintype.card I : ℝ) ≤ 2*∑ i, f i) (r : ℕ) :
    (Fintype.card I : ℝ) / 2^r ≤ ∑ i, f i ^ r := by
  have hh := sum_le_sum (s := univ) fun i _ =>
    one_add_mul_le_pow (show (-2:ℝ) ≤ 2*f i-1 by linarith [hf i]) r
  simp only [show ∀ x : ℝ, 1+(2*x-1) = 2*x by intro x; ring,
    mul_pow,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at hh
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs))) hh


end Witness

end QGCT.Catalog.Split
