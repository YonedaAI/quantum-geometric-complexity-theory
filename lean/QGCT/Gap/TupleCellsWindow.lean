module

public import QGCT.Gap.TupleCellsRegular

/-!
# A linear arity window for polynomially small excess price

For every fixed exponent p and every sufficiently large n,
the construction using j=nᵖ has at most 2n added address
bits. The threshold holds uniformly for all old functions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {j : ℕ}


open Filter
variable {p e : ℕ}

theorem old_upper :
    ∀ᶠ n in atTop, ∀ f : BooleanFunction n, units f ≤ 2^n := by
  obtain ⟨m,hm⟩ := scalar_limit Nat.one_pos
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2] with n hn h₂
  intro f
  have hh := hm n hn f
  rw [one_mul] at hh
  have hi : poolCost {f} ≤ 2^n := by
    rw [Lift.cost_single]
    have he := Nat.mul_le_mul_right (complexity interpretation (single f)) h₂
    omega
  exact (Nat.ceil_le.mpr (Voting.maximum_cost _)).trans hi

theorem depth_bound (p : ℕ) :
    ∀ᶠ n in atTop, ∀ f : BooleanFunction n, depth (n^p) f ≤ n := by
  filter_upwards [old_upper,Nat.eventually_mul_pow_le_pow (24^4) (p*4) (show 1 < 2 by decide),
    Nat.eventually_mul_pow_le_pow 2 p (show 1 < 2 by decide)] with n hu h₁ h₂
  intro f
  apply Nat.clog_le_of_le_pow
  change demand _ _ ≤ mass n
  rw [demand,mass_sq,sq]
  apply max_le
  · rw [threshold,mul_pow 24,← pow_mul]
    exact h₁.trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact Nat.mul_le_mul h₂ (hu f)

def Small (p : ℕ) : Prop :=
  ∃ e, ∀ᶠ n in atTop, ∀ k, 2 ≤ k → k ≤ 2*n → ∀ V : Table (n+k) k,
    Regular V → Near V (n^p) → poolCost (Set.range V) ≤ n^e * 2^k

theorem rate_le (hk : k ≤ 2*n) (hn : 1024*2^e*3^(e+2) ≤ n) :
    Sparse.rate 0 e (n+k) * 2 ≤ n^(e+3) := by
  rw [Sparse.rate,zero_add]
  have hm : n+k ≤ 3*n := by omega
  apply (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (512*2^e)
    (Nat.pow_le_pow_left hm (e+2)))).trans
  rw [mul_pow 3 n,pow_succ n (e+2)]
  exact (show 512*2^e*(3^(e+2)*n^(e+2))*2 =
    n^(e+2)*(1024*2^e*3^(e+2)) by ring).trans_le (Nat.mul_le_mul_left _ hn)

theorem forward (h : PolynomialDistortion) (p : ℕ) : Small p := by
  obtain ⟨e,he⟩ := Sparse.power h 0
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  refine ⟨e+3,?_⟩
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (1024*2^e*3^(e+2)),
    eventually_gt_atTop 0] with n hn h₁ hp
  intro k _ hk V hv hV
  have hh := hm (n+k) (by omega) (Set.range V) (by simpa using hv.thin)
  have hc := (hasFactor_iff_maximum.mp hh).trans
    (mul_le_mul_of_nonneg_left (hV.double (by positivity)) (Nat.cast_nonneg _))
  rw [← mul_assoc] at hc
  have hu : poolCost (Set.range V) ≤ Sparse.rate 0 e (n+k)*2*2^k := by exact_mod_cast hc
  exact hu.trans (Nat.mul_le_mul_right _ (rate_le hk h₁))

end Cells

end QGCT.Gap.Tuple