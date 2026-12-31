module

public import QGCT.Masking.QueryTaggedMoments

/-!
# Uniform bounds on powered moments of the tagged family

A change confined to the first channel is small at all higher powers,
even when the two-bit switch has forced some large common moments.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (base base_pos base_lt rate rate_pos swapped)

variable {n m d c j : ℕ} {A : Finset (BitString n)} {u v : BooleanFunction n} {a z : ℝ}

def amplitude (n d : ℕ) := 4*(Oscillation.mass n (width d) + d)

def factor (n d c : ℕ) := (2*amplitude n d)^c * (4*d)

theorem edited (u u' v : BooleanFunction n) (he : (edits u' u:ℝ) ≤ a)
    (hm : m ≤ d) (xs : Fin m → BitString (n+2)) :
    |moment (table u' v) xs - moment (table u v) xs| ≤ 4*(d:ℝ)*a := by
  have ht := (tv_edits (table u' v) (table u v) d).entries m hm xs
  rw [table_edits,← mul_div_assoc,← mul_assoc] at ht
  have hh := (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^(n+2))).mp ht
  push_cast at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]

theorem bounds (ha : #A = 2*d+1) (h : SparseOffsets A) (hg : Oscillation.Good (width d) v)
    (hp : 0 ≤ a) (he : (edits u (broadcast A v):ℝ) ≤ a^n)
    (hm : m ≤ d) (xs : Fin m → BitString (n+2)) :
    moment (table u v) xs = moment (table (broadcast A v) v) xs ∨
      |moment (table u v) xs| ≤ amplitude n d * base a^n ∧
      |moment (table (broadcast A v) v) xs| ≤ amplitude n d * base a^n := by
  rcases moment_small ha h hg u hm xs with hu|hu
  · exact Or.inl hu
  have hs : Oscillation.scale n 1 ≤ base a^n := by
    rw [Oscillation.scale,one_mul]
    exact pow_le_pow_left₀ (by positivity) (le_max_left ..) _
  have hh : a^n ≤ base a^n := pow_le_pow_left₀ hp (le_max_right ..) _
  have hd := (abs_sub_abs_le_abs_sub ..).trans (edited _ _ v he hm xs)
  have hb := base_pos a
  unfold amplitude
  push_cast
  right
  constructor <;> linarith only [hu,hd,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (Oscillation.mass n (width d))),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d),
    show 0 ≤ (d:ℝ)*base a^n by positivity]

theorem high (ha : #A = 2*d+1) (h : SparseOffsets A) (hg : Oscillation.Good (width d) v)
    (hp : 0 ≤ a) (he : (edits u (broadcast A v):ℝ) ≤ a^n)
    (hm : m ≤ d) (hj : c ≤ j) (hl : 2*((amplitude n d:ℝ)*base a^n) ≤ 2^n) :
    Cycles.Close (table u v) (table (broadcast A v) v) (j+1) m
      (factor n d c * (rate a c)^n * (2^n)^(j-c)) := by
  intro xs
  have hb := base_pos a
  rcases bounds ha h hg hp he hm xs with ht|⟨hh,hr⟩
  · rw [ht,sub_self,abs_zero]
    unfold rate
    positivity
  apply (Dense.high_difference hh hr hl hj).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (edited _ _ v he hm xs)
    (by positivity : 0 ≤ (2*((amplitude n d:ℝ)*base a^n))^c)).trans
  rw [factor,rate,mul_pow,mul_pow,mul_pow,swapped (base a) n c]
  push_cast
  simp only [mul_pow]
  exact le_of_eq (by ring)

def Close (f g : BooleanFunction n) (c d : ℕ) (z : ℝ) :=
  ∀ j ≥ c, ∀ m ≤ d, Cycles.Close f g j m ((2^j/z)^n)

theorem room {D : ℕ → ℕ} (hd : PolynomiallyBounded D) (hp : 0 < a) (hl : a < 2) (hz : 0 < z)
    (hz' : z ≤ 2^(c+1)) (he : rate a c * z < 2^(c+1)) :
    ∀ᶠ n in atTop, ∀ A : Finset (BitString n), #A = 2*D n+1 → SparseOffsets A →
      ∀ v, Oscillation.Good (width (D n)) v →
      ∀ u, edits u (broadcast A v) ≤ ⌊a^n⌋₊ →
      Close (table u v) (table (broadcast A v) v) (c+1) (D n) z := by
  have hw : PolynomiallyBounded (fun n => width (D n)) := by unfold width;fun_prop
  have hh := (Oscillation.poly hw).2
  have ham : PolynomiallyBounded (fun n => amplitude n (D n)) := by unfold amplitude;fun_prop
  have hm : PolynomiallyBounded (fun n => 2*amplitude n (D n)) := by fun_prop
  have hf : PolynomiallyBounded (fun n => factor n (D n) c) := by unfold factor;fun_prop
  filter_upwards [Dense.growth hm (base_pos a) (base_lt hl),Dense.growth hf (rate_pos hp c)
    ((lt_div_iff₀ hz).mpr he)] with n hn ht
  intro A ha h v hg u hu j hj m hM xs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  push_cast at hn
  rw [mul_assoc] at hn
  apply (high ha h hg hp.le ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity)))
    hM (show c ≤ j by omega) hn xs).trans
  apply (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (2^n)^(j-c))).trans
  rw [swapped 2 n (j-c),← mul_pow,div_mul_eq_mul_div,← pow_add,show c+1+(j-c)=j+1 by omega]
  exact pow_le_pow_right₀ ((one_le_div hz).mpr (hz'.trans
    (pow_le_pow_right₀ (by norm_num) hj))) (by omega)

end Coherent.Tagged

end QGCT.Masking
