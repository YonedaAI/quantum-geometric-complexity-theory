module

public import QGCT.Gap.LiftPeriodCost

/-!
# A restricted distortion test with nearly maximal stage growth

For any fixed d, restrict the test to fully essential self-dual
functions of decrease four, two-row cost three and exact period
a greater than 2^floor((m+3-e)/12), where e^d ≤ m. This suffices
for unrestricted polynomial distortion. Both the batch period and
the least optimal integer gate budget equal a, even with reserves.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Colors FourCube

variable {n k d : ℕ}

/-- All costs appearing in this predicate refer to the two-row system. -/
def LongPeriod (d m : ℕ) (f : BooleanFunction m) : Prop :=
  ∃ a b e : ℕ, Period f a b ∧ e^d ≤ m ∧ 2^((m+3-e)/12) < a

theorem fast_stage (t : ℕ) :
    ∃ (n : ℕ) (f : BooleanFunction (n+1)) (a b : ℕ),
      n+4 = 12*2^t ∧ 2^(2^t) ≤ a ∧ Period f a b ∧ poolCost {f} ≤ 5*(n+2)^2+15 := by
  let s := Myc.stage t
  let := s.finite
  have h (m : ℕ) (g : BooleanFunction m) (he : m+3 = 12*2^t)
      (hg : Period g s.a s.b) (hc : poolCost {g} ≤ 5*(m+1)^2+15) :
      ∃ (n : ℕ) (f : BooleanFunction (n+1)) (a b : ℕ),
        n+4 = 12*2^t ∧ 2^(2^t) ≤ a ∧ Period f a b ∧ poolCost {f} ≤ 5*(n+2)^2+15 := by
    cases m with
    | zero => have := Nat.two_pow_pos t; omega
    | succ m => exact ⟨m,g,s.a,s.b,he,s.large,hg,hc⟩
  exact h _ s.M.target s.arity s.period s.M.target_cost

theorem choose_stage (hk : 7 ≤ k) (d : ℕ) :
    ∃ t : ℕ, (2*k+7)^d < 2^t ∧ 2^t ≤ 2*k^(2*d) := by
  let u := (2*k+7)^d
  refine ⟨Nat.log 2 u + 1,Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  rw [pow_succ,mul_comm _ 2,pow_mul]
  have hu : 0 < u := by unfold u; positivity
  exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self 2 hu.ne').trans
    (Nat.pow_le_pow_left (by nlinarith : 2*k+7 ≤ k^2) d))

theorem power_estimates (hk : 20 ≤ k) (hn : n ≤ 24*k^(2*d)) :
    width n k ≤ k^(4*d+6) ∧ 5*(n+2)^2+15+41*k+101 ≤ k^(4*d+6) := by
  have hx : 1 ≤ k^(2*d) := Nat.one_le_pow _ _ (by omega)
  have h₁ : n+2 ≤ k^(2*d+2) := by
    rw [pow_add]
    have hh := Nat.mul_le_mul_left (k^(2*d)) (show 26 ≤ k^2 by nlinarith)
    omega
  have h₂ : (n+2)^2 ≤ k^(4*d+4) := by
    have hu := Nat.pow_le_pow_left h₁ 2
    rw [← pow_mul,show (2*d+2)*2 = 4*d+4 by omega] at hu
    exact hu
  have h₃ : k ≤ k^(4*d+4) := Nat.le_self_pow (by omega) _
  have h₄ : n ≤ (n+2)^2 := by nlinarith
  rw [show 4*d+6 = (4*d+4)+2 by omega,pow_add k (4*d+4)]
  have h₅ := Nat.mul_le_mul_left (k^(4*d+4)) (show 200 ≤ k^2 by nlinarith)
  exact ⟨(width_le n k).trans (by omega),by omega⟩

theorem period_representatives (d : ℕ) : Representatives (LongPeriod d) := by
  refine ⟨4*d+6,20,?_⟩
  intro k hk
  obtain ⟨t,h₁,h₂⟩ := choose_stage (by omega : 7 ≤ k) d
  obtain ⟨n,f,a,b,he,ha,hf,hc⟩ := fast_stage t
  obtain ⟨hw,hs⟩ := power_estimates (n := n) (d := d) hk (by omega)
  refine ⟨n,f,hf.uses,hw,by omega,?_⟩
  intro g
  have hl : n ≤ width n k := Nat.le_add_right _ _
  have hu := width_le n k
  refine ⟨a,b,2*k+7,hf.transfer (transfer_essential hf.uses (by omega) g) (sameClass f g),
    by omega,?_⟩
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) ha

/-- A polynomial comparison on this restricted set of functions is
equivalent to the comparison on all Boolean functions. -/
theorem polynomial_long_period (d : ℕ) :
    PolynomialDistortion ↔ Test (LongPeriod d) :=
  polynomial_via (period_representatives d)


end QGCT.Gap.Slices.Lift
