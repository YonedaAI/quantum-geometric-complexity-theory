module

public import QGCT.Gap.TupleSquareTransfer

/-!
# Exact structural equivalents for constant and polynomial losses

The surrounding price and ordinary cost per output both tend
to one as address length grows. All scalar distortion can
still be detected in the residual ordinary costs.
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


variable {V : Table (n+k) k}


namespace Excess

variable {j L t : ℕ}


open Filter

def Constant : Prop := ∃ b, ∀ n, Scalar n b

def Uniform : Prop := ∃ b, ∀ n, Check n b

def Polynomial : Prop := ∃ e m, ∀ n ≥ m, Check n (n^e)

theorem constant_iff : Constant ↔ Uniform := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,fun n => forward (h n)⟩
  rintro ⟨b,h⟩
  exact ⟨_,fun n => backward (h n)⟩

theorem rate_bound (hn : 8192 ≤ n) (e : ℕ) : rate (n^e) ≤ n^(e*3+1) := by
  have hh : 0 < n^e := Nat.pow_pos (by omega)
  unfold rate
  apply (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (by omega : n^e+1 ≤ 2*n^e) 3)).trans
  rw [mul_pow,← pow_mul,pow_succ _ (e*3),← mul_assoc,mul_comm (1024*_)]
  exact Nat.mul_le_mul_left _ hn

theorem polynomial_iff : PolynomialDistortion ↔ Polynomial := by
  rw [polynomial_iff_eventual]
  constructor
  · rintro ⟨e,m,h⟩
    refine ⟨e+1,max m 9,fun n hn => (forward (h n ((le_max_left _ _).trans hn))).mono ?_⟩
    have hh : 1 ≤ n^e := Nat.pow_pos (by omega)
    rw [pow_succ]
    exact (show 6*n^e+3 ≤ n^e*9 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  rintro ⟨e,m,h⟩
  refine ⟨e*3+1,max m 8192,fun n hn f => ?_⟩
  exact (backward (h n ((le_max_left _ _).trans hn)) f).mono (rate_bound (by omega) _)

theorem unbounded_iff :
    ¬ Constant ↔ ∀ b, ∃ n d, 5 ≤ d ∧ d ≤ n/2+5 ∧ ∃ V : Table (n+4*d) (4*d),
      Window V ∧ area d + b*width d < poolCost (Set.range V) := by
  rw [constant_iff,Uniform]
  unfold Check
  push Not
  rfl

theorem superpolynomial_iff :
    ¬ PolynomialDistortion ↔ ∀ e m, ∃ n ≥ m, ∃ d, 5 ≤ d ∧ d ≤ n/2+5 ∧
      ∃ V : Table (n+4*d) (4*d), Window V ∧
        area d + n^e*width d < poolCost (Set.range V) := by
  rw [polynomial_iff,Polynomial]
  unfold Check
  push Not
  rfl

end Excess

end Cells

end QGCT.Gap.Tuple