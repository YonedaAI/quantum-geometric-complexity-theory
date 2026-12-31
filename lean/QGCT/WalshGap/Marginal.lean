module

public import QGCT.WalshGap.Profiles
public import QGCT.WalshGap.Deviation

/-!
# A large marginal at both exceptional ranks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset Matrix Cslib QGCT.Walsh

namespace QGCT.WalshGap

variable {d k : ℕ} {P : Board d} {t : ℝ} {x : BitString d → ℝ}

def large (A : Board d) (t : ℝ) (k : ℕ) :=
  t^2 * ((k:ℝ)^2 / (2:ℝ)^d + 1 / ((2:ℝ)^d)^3) ≤ ∑ i, (profile A i)^2

theorem large_one {A : Board d} (hp : ∀ i, profile A i = t * (x i)^2)
    (hm : 1 / ((2:ℝ)^d) + 1 / ((2:ℝ)^d)^3 ≤ ∑ i, (x i)^4) :
    large A t 1 := by
  have he (i) : (profile A i)^2 = t^2 * (x i)^4 := by rw [hp]; ring
  unfold large
  simp only [Nat.cast_one,one_pow,he,←mul_sum]
  exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

theorem large_missing {A : Board d} (hk : k+1 = 2^d) (hx : ∑ i, (x i)^2 = 1)
    (hp : ∀ i, profile A i = t * (1 - (x i)^2))
    (hm : 1 / ((2:ℝ)^d) + 1 / ((2:ℝ)^d)^3 ≤ ∑ i, (x i)^4) :
    large A t k := by
  have he (i) : (profile A i)^2 = t^2 * (1 - 2 * (x i)^2 + (x i)^4) := by rw [hp];ring
  have hn : (k:ℝ) + 1 = (2:ℝ)^d := by exact_mod_cast hk
  have hid : (k:ℝ)^2 / (2:ℝ)^d = (2:ℝ)^d - 2 + 1 / (2:ℝ)^d := by
    rw [show (k:ℝ) = (2:ℝ)^d - 1 by linarith]
    field_simp
    ring
  unfold large
  simp only [he,←mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    Frames.count,hx,mul_one,hid]
  exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (sq_nonneg _)

theorem line_choice (hd : Odd d) (hl : 3 ≤ d)
    (hx : ∑ i, (x i)^2 = 1) (hp : ∀ i j, P i j = x i * x j) (t : ℝ) :
    large (t • (exactMatrix false * P)) t 1 ∨ large (t • (exactMatrix false * P))ᵀ t 1 := by
  rcases le_max_iff.mp (deviation hd hl x _ hx (rotated_id x)) with h|h
  · right
    apply large_one _ h
    intro i
    rw [Matrix.transpose_smul,profile_scale,profile_column,hp,sq]
  · left
    exact large_one (fun i => by rw [profile_scale,profile_line hp]) h

theorem complement_choice (hd : Odd d) (hl : 3 ≤ d) (hk : k + 1 = 2^d)
    (hx : ∑ i, (x i)^2 = 1) (hp : ∀ i j, (1-P) i j = x i * x j) (t : ℝ) :
    large (t • (exactMatrix false * P)) t k ∨ large (t • (exactMatrix false * P))ᵀ t k := by
  rcases le_max_iff.mp (deviation hd hl x _ hx (rotated_id x)) with h|h
  · right
    apply large_missing hk hx _ h
    intro i
    have hh := hp i i
    rw [Matrix.sub_apply,Matrix.one_apply_eq] at hh
    rw [Matrix.transpose_smul,profile_scale,profile_column,sq]
    congr 1
    linarith
  · left
    apply large_missing hk (rotated_norm hx) _ h
    intro i
    have hh := profile_line hp i
    rw [profile_complement] at hh
    rw [profile_scale]
    congr 1
    linarith

end QGCT.WalshGap
