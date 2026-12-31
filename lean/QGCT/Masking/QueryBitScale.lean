module

public import QGCT.Masking.QueryBitJoint
public import QGCT.Moments.Classes

/-!
# Certificate obstructions at the resolving order

The project's canonical order is sublinear. Thus every polynomial list
length has simultaneous lower bounds on one-sided quantum certification
and on every low-side classical certificate, at precisely the order used
in the constructive comparison theorem.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch Cslib.QueryComplexity Asymptotics Filter

namespace Coherent.Binary

theorem half_order_multiple {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, k * halfOrder n ≤ n := by
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have h₀ : k ≤ n := (Nat.lt_two_pow_self (n := k)).le.trans hn
  have hh : k ≤ k * (n / k) := Nat.le_mul_of_pos_right _ ((Nat.div_pos h₀ hk))
  have hu : n+1 ≤ k*(2*(n/k)) := by
    have hl := Nat.mod_lt n hk
    have he := Nat.mod_add_div n k
    rw [show k*(2*(n/k)) = 2*(k*(n/k)) by ring]
    omega
  have hr : halfOrder n ≤ n / k := by
    rw [order_iff,Resolves]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hn.trans (Nat.le_add_right _ _)) _
  exact (Nat.mul_le_mul_left k hr).trans (Nat.mul_div_le ..)

theorem half_order_sublinear :
    (fun n => (halfOrder n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / c)
  have hp : 0 < k := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 1/c).trans hk)
  filter_upwards [half_order_multiple hp] with n hn
  simp only [Real.norm_natCast]
  have he : (k:ℝ) * halfOrder n ≤ n := by exact_mod_cast hn
  have hh := (div_lt_iff₀ hc).mp hk
  linarith only [mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (halfOrder n) : (0:ℝ) ≤ _)]

/-- The both-sided cutoff is a separate query problem. These implications
only ask a certifier to be nonzero at a single low input. -/
def CostlyLow {n m : ℕ} (D : Probe n m) (t k : ℕ) : Prop :=
  (∀ q (E : Experiment n q), CertifiesLow D t E → (k-1)*2^n < 2*k*q) ∧
  (∀ (N : ℕ) (e : BitString n ≃ Fin N) (R : BooleanFunction N),
    (∀ f, R (Table.encode e f) = true → D.Below f t) →
    ∀ x, R x = true →
      (k-1)*2^n < k*certificateComplexityAt R x ∧
      ((k:ℝ)-1)*2^n < k*(1 + maximumPrice {R}))

theorem costly_low {M : ℕ → ℕ} (hm : PolynomiallyBounded M) (hp : ∀ᶠ n in atTop, 0 < M n)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, ∀ u : BooleanFunction n, ∀ z : Fin (M n) → BitString n,
      CostlyLow (labelled u z) (halfOrder n) k := by
  filter_upwards [half_lower half_order_sublinear hm hp hk,full_lower half_order_sublinear hm hp hk]
    with n hq hc
  intro u z
  refine ⟨hq u z,fun N e R hR x hx => ?_⟩
  have hu := hc N e u z R hR x hx
  refine ⟨hu,?_⟩
  have he := (Nat.cast_lt (α := ℝ)).mpr hu
  rw [Nat.cast_mul,Nat.cast_sub hk] at he
  push_cast at he
  exact he.trans_le (mul_le_mul_of_nonneg_left (partial_price R x) (Nat.cast_nonneg _))

end Coherent.Binary

end QGCT.Masking
