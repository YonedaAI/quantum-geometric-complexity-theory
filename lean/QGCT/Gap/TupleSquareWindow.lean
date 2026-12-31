module

public import QGCT.Gap.TupleSquareDepth

/-!
# Near-optimal absolute and relative costs simultaneously

The admissible partitions have M=t⁴ cells and are symmetric
under translations. The excess price lies in [t²/4,4t²].
Even ordinary cost is at most M+t³. Both costs per label tend
to one with increasing address length.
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


structure Window (V : Table (n+4*d) (4*d)) : Prop where
  regular : Regular V
  binary : Binary V
  low : 4*(area d:ℝ) + width d ≤ 4*maximumPrice (Set.range V)
  high : maximumPrice (Set.range V) ≤ area d + 4*(width d:ℝ)
  cost : poolCost (Set.range V) ≤ area d + volume d

def Check (n b : ℕ) : Prop :=
  ∀ d, 5 ≤ d → d ≤ n/2+5 → ∀ V : Table (n+4*d) (4*d),
    Window V → poolCost (Set.range V) ≤ area d + b * width d

theorem width_large (hd : 5 ≤ d) : 1024 ≤ width d :=
  Nat.pow_le_pow_left (wide hd) 2

theorem window (h : Enough f d) : Window (cell (k:=4*d) f) := by
  obtain ⟨hd,hp,hc⟩ := h
  have hr := Cells.regular f (show 2 ≤ 4*d by omega)
  refine ⟨hr,binary _ _,floor hd hr,?_,?_⟩
  · have hw : maximumPrice {f} ≤ width d :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hp)
    have hh := (shared f hd).price
    rw [Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
    change maximumPrice (cells f (4*d)) ≤ _
    linarith
  have hh := (shared f hd).cost
  rw [one_mul] at hh
  have hw : 6*width d ≤ volume d := by
    rw [volume,pow_succ,width,mul_comm 6]
    exact Nat.mul_le_mul_left _ ((by decide : 6 ≤ 32).trans (wide hd))
  change poolCost (cells f (4*d)) ≤ _
  omega

theorem choice (f : BooleanFunction n) :
    5 ≤ selected f ∧ selected f ≤ n/2+5 ∧ Window (cell (k:=4*selected f) f) :=
  ⟨(selected_spec f).1,selected_le f,window (selected_spec f)⟩

theorem Check.mono (h : Check n b) (hb : b ≤ m) : Check n m :=
  fun d hd hu V hv => (h d hd hu V hv).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)

theorem Check.limits (h : Check n b) (f : BooleanFunction n) :
    poolCost {f} ≤ (b+1)*width (selected f) := by
  obtain ⟨hd,hu,hv⟩ := choice f
  have hm : poolCost (cells f (4*selected f)) ≤ area (selected f) + b*width (selected f) :=
    h _ hd hu _ hv
  have := cost_min f hd
  have := width_large hd
  rw [add_mul,one_mul]
  omega

end Excess

end Cells

end QGCT.Gap.Tuple