module

public import QGCT.Lacunary.Denominator
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Exact propagation of roots to rational prefixes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

namespace QGCT.Lacunary

def Fast (T : ℕ → ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |f n - x| * T n ≤ C

variable {ι : Type*} {T D : ℕ → ℕ} {f g : ℕ → ℝ} {x y : ℝ}

theorem Fast.add (hf : Fast T f x) (hg : Fast T g y) :
    Fast T (fun n => f n + g n) (x+y) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,g'⟩ := hg
  refine ⟨a+b,add_pos ha hb,?_⟩
  filter_upwards [h,g'] with n hf hg
  rw [add_sub_add_comm]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg _)).trans
  rw [add_mul]
  exact add_le_add hf hg

theorem Fast.mul (hf : Fast T f x) (hg : Fast T g y) (hb : ∀ n, |g n| ≤ 1) :
    Fast T (fun n => f n * g n) (x*y) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb',g'⟩ := hg
  refine ⟨a + |x| * b,by positivity,?_⟩
  filter_upwards [h,g'] with n hf hg
  rw [show f n * g n - x * y = (f n-x)*g n + x*(g n-y) by ring]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg _)).trans
  rw [add_mul,abs_mul,abs_mul,mul_assoc |x|]
  exact add_le_add ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
    (hb n)) (Nat.cast_nonneg _)).trans hf) (mul_le_mul_of_nonneg_left hg (abs_nonneg _))

theorem Fast.eval {w : ℕ → ι → ℝ} {z : ι → ℝ} (h : ∀ i, Fast T (fun n => w n i) (z i))
    (hb : ∀ n i, |w n i| ≤ 1) (p : MvPolynomial ι ℚ) :
    Fast T (fun n => aeval (w n) p) (aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨1,one_pos,Eventually.of_forall fun _ => by simp⟩
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,aeval_X] using hp.mul (h i) (fun n => hb n i)

def scale (n : ℕ) := 2 ^ n.factorial * n.factorial
def speed (n : ℕ) := 2 ^ (n+1).factorial

theorem scale_pos (n : ℕ) : 0 < scale n := Nat.mul_pos (by positivity) (Nat.factorial_pos _)

theorem scale_gap (n r : ℕ) (hn : 2*r ≤ n) : scale n ^ r * 2^n ≤ speed n := by
  have hd : scale n ≤ 2^(2*n.factorial) := by
    rw [scale,two_mul,pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd r)).trans
  rw [← pow_mul,← pow_add,speed,Nat.factorial_succ]
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul,one_mul,mul_right_comm]
  exact add_le_add (Nat.mul_le_mul_right _ hn) (Nat.self_le_factorial _)

theorem rigidity (hf : Moderate scale f) (hg : Fast speed f 0) :
    ∀ᶠ n in atTop, f n = 0 := by
  obtain ⟨c,r,hc,h⟩ := hf
  obtain ⟨a,ha,g⟩ := hg
  obtain ⟨N,hN⟩ := exists_nat_gt (a*c)
  filter_upwards [h,g,eventually_ge_atTop N,eventually_ge_atTop (2*r)] with n hf hg hn hr
  rw [sub_zero] at hg
  by_contra hne
  have he := hf.gap hne (Nat.mul_pos hc (pow_pos (scale_pos n) _))
  have hs : ((scale n:ℝ) ^ r * 2^n) ≤ speed n := by exact_mod_cast scale_gap n r hr
  have hl : a*c < (2:ℝ)^n := hN.trans (by exact_mod_cast hn.trans_lt Nat.lt_two_pow_self)
  apply hl.not_ge
  calc
    (2:ℝ)^n ≤ (↑(c*scale n^r):ℝ) * |f n| * 2^n :=
      le_mul_of_one_le_left (by positivity) he
    _ = |f n| * ((scale n:ℝ)^r*2^n) * c := by push_cast; ring
    _ ≤ |f n| * (speed n:ℝ) * c := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ a * c := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)

theorem eventual_root {w : ℕ → ι → ℝ} {z : ι → ℝ}
    (hm : ∀ i, Moderate scale (fun n => w n i))
    (hf : ∀ i, Fast speed (fun n => w n i) (z i)) (hb : ∀ n i, |w n i| ≤ 1)
    {p : MvPolynomial ι ℚ} (hp : aeval z p = 0) :
    ∀ᶠ n in atTop, aeval (w n) p = 0 :=
  rigidity (Moderate.eval hm p) (hp ▸ Fast.eval hf hb p)

end QGCT.Lacunary
