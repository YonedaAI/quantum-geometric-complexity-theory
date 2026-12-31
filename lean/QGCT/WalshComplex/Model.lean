module

public import QGCT.WalshComplex.Transform
public import QGCT.WalshComplex.Lower

/-!
# Truncating complex Walsh modes at a fixed rank and price
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.WalshComplex

open Cslib QGCT.Walsh Matrix
open scoped ComplexConjugate InnerProductSpace

variable {d r : ℕ} {B θ a : ℝ} {I J S : Type} [Fintype S]

variable (J : Fin r ↪ BitString d) (a : ℝ)

def approx : Table d :=
  Matrix.of fun x y => ∑ i, (a:ℂ) * l (J i) x * conj (v (J i) y)

theorem rank : (approx J a).rank ≤ r := by
  let U : Matrix (BitString d) (Fin r) ℂ := Matrix.of fun x i => (a:ℂ) * l (J i) x
  let V : Matrix (Fin r) (BitString d) ℂ := Matrix.of fun i y => conj (v (J i) y)
  have he : approx J a = U*V := by
    ext x y
    simp only [approx, U, V, Matrix.mul_apply, Matrix.of_apply]
  rw [he]
  exact (rank_mul_le_left _ _).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin _))

def factor (a : ℝ) (x : Fin r → ℂ) : Space (Fin r) :=
  WithLp.toLp 2 fun i => (Real.sqrt a : ℂ) * conj (x i)

theorem factor_norm {a : ℝ} (ha : 0 ≤ a) (x : Fin r → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    ‖factor a x‖^2 = a*r := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [factor, norm_mul, Complex.norm_conj, hx, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem price (ha : 0 ≤ a) (hb : a*r ≤ B) : Budget (approx J a) B := by
  refine ⟨Fin r, inferInstance, fun x => factor a (fun i => l (J i) x),
    fun y => factor a (fun i => v (J i) y), ?_, ?_, ?_⟩
  · intro x y
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, factor, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]
    ring
  · exact fun x => (factor_norm ha _ fun i => l_norm (J i) x).le.trans hb
  exact fun y => (factor_norm ha _ fun i => v_norm (J i) y).le.trans hb

theorem action (x : BitString d) (k : Fin r) :
    ∑ y, approx J a x y * v (J k) y = (a:ℂ) * l (J k) x * 2^d := by
  simp only [approx, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, mul_comm (conj (v _ _)) (v _ _), ← mul_sum, orthogonal,
    J.injective.eq_iff, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

/-- Evaluate against the conjugate of the approximant. -/
theorem test (x : BitString d) (g : BitString d → ℂ) :
    ∑ y, g y * conj (approx J a x y) =
      ∑ i, (a * conj (l (J i) x)) * ∑ y, g y * v (J i) y := by
  simp only [approx, Matrix.of_apply, map_sum, map_mul, Complex.conj_ofReal,
    Complex.conj_conj, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

theorem test_row (x : BitString d) :
    ∑ y, ‖approx J a x y‖^2 = r * (a^2 * 2^d) := by
  have h := test J a x (fun y => approx J a x y)
  have hl (i) : (a * conj (l (J i) x)) * (a * l (J i) x * (2:ℂ)^d) = a^2 * (2:ℂ)^d := by
    calc
      _ = (a:ℂ)^2 * 2^d * (l (J i) x * conj (l (J i) x)) := by ring
      _ = _ := by rw [Complex.mul_conj', l_norm]; simp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, ← Complex.mul_conj']
  rw [h]
  simp only [action, hl, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem test_target (x : BitString d) :
    (∑ y, kernel false x y * (approx J a x y).re) = r * (a * Real.sqrt (2^d)) := by
  have h := test J a x (fun y => (kernel false x y:ℂ))
  have hl (i) : (a * conj (l (J i) x)) * (↑(Real.sqrt (2^d)) * l (J i) x) =
      ((a * Real.sqrt (2^d) : ℝ):ℂ) := by
    calc
      _ = (a:ℂ) * ↑(Real.sqrt (2^d)) * (l (J i) x * conj (l (J i) x)) := by ring
      _ = _ := by rw [Complex.mul_conj', l_norm]; simp
  have ht : ∑ y, (kernel false x y:ℂ) * conj (approx J a x y) =
      ((r * (a * Real.sqrt (2^d)) : ℝ):ℂ) := by
    rw [h, Complex.ofReal_mul, Complex.ofReal_natCast]
    simp only [relation, hl, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, zero_mul, sub_zero] using congrArg Complex.re ht

theorem loss_exact :
    distSq (approx J a) = optimum d r (a * Real.sqrt (2^d)) := by
  have he : sizeSq (approx J a) = (2:ℝ)^d * (r * (a^2*2^d)) := by
    rw [sizeSq, sum_comm]
    simp only [test_row, sum_const, nsmul_eq_mul, Frames.count]
  have hp : corr (approx J a) = (2:ℝ)^d * (r * (a * Real.sqrt (2^d))) := by
    simp only [corr, pairing, realPart, Matrix.of_apply, test_target, sum_const,
      nsmul_eq_mul, Frames.count]
  rw [dist_formula, he, hp, optimum, mul_pow a, Real.sq_sqrt (by positivity)]
  ring

theorem realizes (hr : r ≤ 2^d) {b : ℝ} (ha : 0 ≤ b) (hb : b*r ≤ B) :
    optimum d r (b * Real.sqrt (2^d)) ∈ errors d r B := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (BitString d) by
      simpa [BitString, Fintype.card_fun] using hr)
  exact ⟨_, rank j b, price j b ha hb, loss_exact j b⟩

theorem minimum (hr : r ≤ 2^d) (hp : 0 < r) (hb : 0 ≤ B) :
    IsLeast (errors d r B) (optimum d r (min (B * Real.sqrt (2^d) / r) 1)) := by
  let s := Real.sqrt ((2:ℝ)^d)
  have hs : 0 < s := by unfold s; positivity
  have hm : (0:ℝ) < r := by exact_mod_cast hp
  rcases le_total (B*s/(r:ℝ)) 1 with h|h
  · rw [min_eq_left h]
    have he : B*s/(r:ℝ) = (B/r)*s := by ring
    refine ⟨?_, fun _ h' => bound h (.inl (div_mul_cancel₀ _ hm.ne').symm) h'⟩
    rw [he]
    exact realizes hr (by positivity) (div_mul_cancel₀ _ hm.ne').le
  rw [min_eq_right h]
  refine ⟨?_, fun _ h' => bound le_rfl (.inr rfl) h'⟩
  have hk : (1:ℝ)/s*r ≤ B := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hs]
    exact (one_le_div hm).mp h
  have hh := realizes hr (by positivity) hk
  rwa [show 1/s * Real.sqrt ((2:ℝ)^d) = 1 from div_mul_cancel₀ _ hs.ne'] at hh

theorem strict_advantage (hd : Odd d) (hr : r = 1 ∨ r+1 = 2^d)
    (hle : r ≤ 2^d) (hp : 0 < r) (hb : 0 < B) (hu : B * Real.sqrt (2^d) ≤ r) :
    ∃ t u, IsLeast (errors d r B) t ∧ IsLeast (possible d r B) u ∧ t < u := by
  have ht := minimum hle hp hb.le
  have hm : (0:ℝ) < r := by exact_mod_cast hp
  have h := (div_le_one hm).mpr hu
  rw [min_eq_left h] at ht
  obtain ⟨u, hu'⟩ := Frames.attained d r hb.le
  exact ⟨_, u, ht, hu', Frames.strict hd hr (by positivity) h (div_mul_cancel₀ _ hm.ne').symm hu'.1⟩
end QGCT.WalshComplex
