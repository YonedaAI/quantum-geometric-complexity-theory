module

public import QGCT.Masking.QueryEnergyTransfer
public import QGCT.Masking.QueryDenseInverse

/-!
# A linear lower bound separating initial and intermediate support

An experiment resolving a quiet edit at base b must pay in initial
support or in the columns of its intermediate gates. The initial
support exponent counts with half the weight of a gate exponent.
At b = 2 this forces an initial support exponent arbitrarily close
to (c−1)n for constant queries and monomial intervening gates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Dense.Quadratic

variable {n m c d k t q : ℕ} {p : ℕ → ℕ} {g f : BooleanFunction n} {E : Experiment n k}
    {b z v μ : ℝ}

def bits (k q : ℕ) (p : ℕ → ℕ) := q + 4*k + 2*∑ i ∈ range (k-1), p i

theorem amount_sq (k q : ℕ) (p : ℕ → ℕ) :
    amount k q p ^ 2 = (2:ℝ)^(bits k q p) := by
  rw [amount,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,← pow_add]
  congr 1
  unfold bits
  omega

theorem lower (h : Quiet g m c d z) (hb : 0 < b) (hz : b < z)
    (he : edits f g ≤ m) (hk : 2*k ≤ d) (hE : 1/b^n < distance E c g f)
    (hp : Sparse E q p) :
    2*n*Real.log (z/b) < (bits k q p:ℝ) * Real.log 2 := by
  have hu := h.large hb (hb.trans hz) he hk hE hp.bound
  have hl : 0 < z := hb.trans hz
  have hh := pow_lt_pow_left₀ hu (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [amount_sq] at hh
  have hv := Real.log_lt_log (by positivity) hh
  rw [Real.log_pow,Real.log_pow,Real.log_pow] at hv
  push_cast at hv
  linarith only [hv]

theorem choose_rate (hμ : 0 ≤ μ) (hc : μ < (c:ℝ)-1) :
    ∃ z : ℝ, 2 < z ∧ z^2 < 2^(c+1) ∧ μ * Real.log 2 < 2 * Real.log (z/2) := by
  obtain ⟨r,hr,hl⟩ := exists_between hc
  let z := 2 * Real.exp (r * Real.log 2 / 2)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh := hμ.trans_lt hr
  have hz : 2 < z := (lt_mul_of_one_lt_right (by norm_num) (Real.one_lt_exp_iff.mpr
    (by positivity : 0 < r * Real.log 2 / 2)))
  have ht : 2 * Real.log (z/2) = r * Real.log 2 := by
    rw [show z/2 = Real.exp (r * Real.log 2 / 2) by unfold z;ring,Real.log_exp]
    ring
  refine ⟨z,hz,?_,(mul_lt_mul_of_pos_right hr h₂).trans_eq ht.symm⟩
  have hp : 0 < z := by linarith
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  rw [Real.log_div hp.ne' (by norm_num)] at ht
  push_cast
  linarith only [ht,mul_lt_mul_of_pos_right hl h₂]

def Requires (g : BooleanFunction n) (m c d : ℕ) (μ : ℝ) :=
  ∀ f, edits f g ≤ m → ∀ j ≥ c, ∀ k, 2*k ≤ d →
    ∀ E : Experiment n k, 1/(2:ℝ)^n < distance E j g f →
      ∀ q p, Sparse E q p → μ*n < bits k q p

theorem required (h : Tail g m c d z) (hz : 2 < z)
    (hμ : μ * Real.log 2 < 2 * Real.log (z/2)) : Requires g m c d μ := by
  intro f he j hj k hk E hE q p hp
  have hu := lower (h j hj) (by norm_num) hz he hk hE hp
  apply lt_of_mul_lt_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  linarith only [hu,mul_le_mul_of_nonneg_left hμ.le (Nat.cast_nonneg (α := ℝ) n)]

theorem barriers (hc : 2 ≤ c) (hμ : 0 ≤ μ) (hl : μ < (c:ℝ)-1) :
    ∃ z a : ℝ, 2 < z ∧ 1 < a ∧ a < Real.sqrt 2 ∧
      ∀ D, PolynomiallyBounded D → ∃ G : Tables, PolynomiallyBounded (fun n => size (G n)) ∧
      ∀ v : ℝ, 1 < v → v^2 < a → ∀ᶠ n in atTop,
        Sphere (G n) ⌊a^n⌋₊ c (2*c+1) (D n) 2 z v ∧
        Requires (G n) ⌊a^n⌋₊ c (D n + 2*(2*c+1)) μ := by
  obtain ⟨z,hz,hz',hr⟩ := choose_rate hμ hl
  obtain ⟨a,ha,ha',hh⟩ := inverse hc hz hz'
  refine ⟨z,a,hz,ha,ha',?_⟩
  intro D hd
  obtain ⟨G,hG⟩ := hh D hd
  refine ⟨G,hG.easy,?_⟩
  intro v hv he
  have hp : a < 2 := ha'.trans (by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num)
  filter_upwards [hG.spheres hv he hp] with n hn
  exact ⟨hn,required hn.tail hz hr⟩

end Coherent.Dense.Quadratic

end QGCT.Masking
