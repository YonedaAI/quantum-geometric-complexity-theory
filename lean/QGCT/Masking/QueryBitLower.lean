module

public import QGCT.Masking.QueryBitFaces

/-!
# A nearly half-table lower bound for certifying a low probe value

The verifier may choose its positive input. For sublinear order and
polynomial lists, every experiment positive somewhere but never on a
high value needs at least (1/2 − o(1)) times the number of entries.
The finite result admits very small positive error as well.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Asymptotics Filter

namespace Coherent.Binary

variable {n m t q k : ℕ} {z : Fin m → BitString n}
    {u : BooleanFunction n} {α ε : ℝ}

theorem leakage (E : Experiment n q) (hm : 0 < m) (ha : 0 ≤ α)
    (hq : 2*(q:ℝ) + α*2^n ≤ 2^n) (ht : (m:ℝ)^2 ≤ 2*2^n*α^(2*t))
    (hε : 0 ≤ ε) (h : ∀ g, ¬ (labelled u z).Below g t → E.accept g ≤ ε) (f : BooleanFunction n) :
    E.accept f ≤ (2 * 2^n + 1 : ℝ)^(2*q) * ε :=
  E.face_bound (high_faces u z hm ha hq ht) hε h f

/-- A general low-side certificate. No lower bound on acceptance is
required beyond positivity at a single point. -/
def CertifiesLow (D : Probe n m) (t : ℕ) (E : Experiment n q) : Prop :=
  (∃ g, 0 < E.accept g) ∧ ∀ g, ¬ D.Below g t → E.accept g = 0

theorem CertifiesLow.lower {E : Experiment n q} (h : CertifiesLow (labelled u z) t E)
    (hm : 0 < m) (ha : 0 ≤ α) (ht : (m:ℝ)^2 ≤ 2*2^n*α^(2*t)) :
    (1-α)*2^n < 2*(q:ℝ) := by
  by_contra! hq
  obtain ⟨g,hg⟩ := h.1
  have he := leakage E hm ha (by linarith only [hq]) ht le_rfl
    (fun f hf => (h.2 f hf).le) g
  exact hg.not_ge (by simpa using he)

theorem CertifiesLow.natural {E : Experiment n q} (h : CertifiesLow (labelled u z) t E)
    (hm : 0 < m) (hk : 0 < k) (ht : m^2 * k^(2*t) ≤ 2^(n+1)) :
    (k-1)*2^n < 2*k*q := by
  have hp : (0:ℝ) < k := by positivity
  have h' : (m:ℝ)^2 ≤ 2*2^n*((k:ℝ)⁻¹)^(2*t) := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm (2:ℝ),← pow_succ]
    exact_mod_cast ht
  have hu := h.lower hm (inv_nonneg.mpr hp.le) h'
  have hh := mul_lt_mul_of_pos_left hu hp
  rw [← mul_assoc,mul_sub,mul_one,mul_inv_cancel₀ hp.ne'] at hh
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_sub hk]
  push_cast
  linarith only [hh]

variable {T M : ℕ → ℕ}

theorem order_room (hT : (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)))
    (hM : PolynomiallyBounded M) (hk : 0 < k) :
    ∀ᶠ n in atTop, M n ^ 2 * k ^ (2*T n) ≤ 2^(n+1) := by
  obtain ⟨d,hd⟩ : PolynomiallyBounded (fun n => M n^4) := by fun_prop
  have hh := hT.bound (show (0:ℝ) < (4*(k:ℝ))⁻¹ by positivity)
  filter_upwards [hd,power_domination d,hh] with n hm hp h
  simp only [Real.norm_natCast] at h
  have hn : k*(2*T n*2) ≤ n := by
    have he := (le_inv_mul_iff₀ (by positivity : (0:ℝ) < 4*k)).mp h
    exact_mod_cast (show (k:ℝ)*(2*T n*2) ≤ n by linarith only [he])
  have h₁ : (M n^2)^2 ≤ 2^n := by
    rw [← pow_mul]
    exact hm.trans hp.le
  have h₂ : (k^(2*T n))^2 ≤ 2^n := by
    rw [← pow_mul]
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hn
  have he := Nat.mul_le_mul h₁ h₂
  rw [← mul_pow,← pow_two] at he
  exact (show M n ^ 2 * k ^ (2*T n) ≤ 2^n by
    by_contra! hh
    exact he.not_gt (Nat.pow_lt_pow_left hh (by decide))).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem half_lower (hT : (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)))
    (hM : PolynomiallyBounded M) (hpos : ∀ᶠ n in atTop, 0 < M n) (hk : 0 < k) :
    ∀ᶠ n in atTop, ∀ u : BooleanFunction n, ∀ z : Fin (M n) → BitString n,
      ∀ q (E : Experiment n q), CertifiesLow (labelled u z) (T n) E →
        (k-1)*2^n < 2*k*q := by
  filter_upwards [order_room hT hM hk,hpos] with n hn hm
  exact fun _ _ _ _ h => h.natural hm hk hn

end Coherent.Binary

end QGCT.Masking
