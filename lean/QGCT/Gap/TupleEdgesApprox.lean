module

public import QGCT.Gap.TupleEdgesSharp

/-!
# Uniform real error for the decoder's helper count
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


namespace Edges

variable {g G : ℕ}

variable {P : Scheme g G} {u v : BitString (arity g d)} {i j : Fin G}


theorem controls (k : ℕ) : k+1 ≤ error k := by
  have hh : k/6 < 2^(k/6) := Nat.lt_two_pow_self
  have hl : 2^(k/6) ≤ 4^(k/6) := Nat.pow_le_pow_left (by decide) _
  unfold error
  omega

theorem sqrt_interval (m : ℕ) :
    (Nat.sqrt m:ℝ) ≤ Real.sqrt m ∧ Real.sqrt m ≤ (Nat.sqrt m:ℝ)+1 := by
  constructor
  · exact (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by rw [sq]; exact_mod_cast Nat.sqrt_le m)
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [sq]
    exact_mod_cast (Nat.lt_succ_sqrt m).le⟩)

def normalized (k : ℕ) :=
  ((poolCost (library k):ℝ) - 2^k) / Real.sqrt (2^k)

theorem absolute (hk : 2 ≤ k) :
    |(poolCost (library k):ℝ) - 2^k - Real.sqrt 2 * Real.sqrt (2^k)| ≤ error k := by
  obtain ⟨h₁,h₂⟩ := sharp hk
  have hu : (2:ℝ)^k + Nat.sqrt (2*2^k) ≤ poolCost (library k) + (k:ℝ) := by exact_mod_cast h₁
  have hv : (poolCost (library k):ℝ) ≤ 2^k + Nat.sqrt (2*2^k) + (error k:ℝ) := by
    unfold error
    exact_mod_cast h₂
  have hc : (k:ℝ)+1 ≤ error k := by exact_mod_cast controls k
  have hm := sqrt_interval (2*2^k)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_mul (by positivity)] at hm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Edges

end Cells

end QGCT.Gap.Tuple