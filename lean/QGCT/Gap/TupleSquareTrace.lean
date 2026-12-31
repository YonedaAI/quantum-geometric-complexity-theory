module

public import QGCT.Gap.TupleSquareEquivalence

/-!
# Finite helper-only exchanges

Every helper-only run in a binary partition yields a lower
bound from its old scalar predicate and a second lower bound
from the square-root charge. Combining them controls the
one-copy helper cost under any scalar distortion bound.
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


variable {c : ℕ}

theorem helper_cost (h : Regular V)
    (hr : Terminal.Helpers (Set.range V) (Set.range V) N c) :
    N*maximumPrice (Set.range V) ≤ (c:ℝ) + N*2^k := by
  obtain ⟨C,hC⟩ := bounded_overhead (Set.range V)
  have hh := hr.lower
  rw [h.card] at hh
  exact (hC N).1.trans (by exact_mod_cast hh)

theorem helper_floor (hd : 5 ≤ d) {V : Table (n+4*d) (4*d)} (h : Regular V)
    (hr : Terminal.Helpers (Set.range V) (Set.range V) N c) :
    N*width d ≤ 4*c := by
  have hh := helper_cost h hr
  have he : (area d:ℝ) = (2:ℝ)^(4*d) := by rw [area_eq,Nat.cast_pow,Nat.cast_ofNat]
  rw [← he] at hh
  have hi := mul_le_mul_of_nonneg_left (floor hd h) (Nat.cast_nonneg N)
  have hu : (N:ℝ)*width d ≤ 4*c := by linarith
  exact_mod_cast hu

theorem helper_read (hd : 5 ≤ d) {V : Table (n+4*d) (4*d)}
    (h : Regular V) (h₀ : Binary V)
    (hr : Terminal.Helpers (Set.range V) (Set.range V) N c) :
    N*maximumPrice {read V} ≤ 2*(c:ℝ) := by
  have hh := helper_cost h hr
  have he : (area d:ℝ) = (2:ℝ)^(4*d) := by rw [area_eq,Nat.cast_pow,Nat.cast_ofNat]
  rw [← he] at hh
  have hi := price_min (read V) hd
  have hu : cells (read V) (4*d) = Set.range V := congrArg Set.range (recover h h₀).symm
  rw [hu] at hi
  have hm := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg N)
  have hq : 2*N ≤ c := by
    have hx := helper_floor hd h hr
    have hy := Nat.mul_le_mul_left N (width_large hd)
    omega
  have ht : 2*(N:ℝ) ≤ c := by exact_mod_cast hq
  linarith

theorem simulate (hs : Scalar n b) (hd : 5 ≤ d) {V : Table (n+4*d) (4*d)}
    (h : Regular V) (h₀ : Binary V)
    (hr : Terminal.Helpers (Set.range V) (Set.range V) N c) :
    N*(poolCost (Set.range V)-area d) ≤ (2*b+12)*c := by
  have hm := mul_le_mul_of_nonneg_left (hasFactor_iff_maximum.mp (hs (read V))) (Nat.cast_nonneg N)
  have hh := mul_le_mul_of_nonneg_left (helper_read hd h h₀ hr) (Nat.cast_nonneg b)
  have he : (N:ℝ)*poolCost {read V} ≤ 2*b*(c:ℝ) := by linarith only [hh,hm]
  have hl : N*poolCost {read V} ≤ 2*b*c := by exact_mod_cast he
  have hu := (shared (read V) hd).cost
  have hv : cells (read V) (4*d) = Set.range V := congrArg Set.range (recover h h₀).symm
  rw [hv,one_mul] at hu
  have hq : poolCost (Set.range V)-area d ≤ poolCost {read V}+3*width d := by omega
  apply (Nat.mul_le_mul_left N hq).trans
  rw [mul_add,add_mul,mul_left_comm N 3]
  exact Nat.add_le_add hl (by have := helper_floor hd h hr; omega)

end Excess

end Cells

end QGCT.Gap.Tuple