module

public import QGCT.Gap.TupleSquareSlice

/-!
# The square-root scale on addresses split four ways

With t=2^d there are t^4 labels. The shared decoder needs
at most t^4 + 3t² gates once d is at least five. Even on the
cheapest regular partitions the excess price is at least
t²/4.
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


def side (d : ℕ) := 2^d

def width (d : ℕ) := side d ^ 2

def volume (d : ℕ) := side d ^ 3

def area (d : ℕ) := side d ^ 4

theorem area_eq (d : ℕ) : area d = 2^(4*d) := by rw [area,side,← pow_mul,mul_comm]

theorem width_sq (d : ℕ) : width d ^ 2 = area d := by rw [width,area,← pow_mul]

theorem wide (hd : 5 ≤ d) : 32 ≤ side d :=
  Nat.pow_le_pow_right (show 0 < 2 by decide) hd

theorem triple (hd : 5 ≤ d) : Library.extra (4*d) ≤ 3*width d := by
  have hm := Nat.lt_two_pow_self (n:=d)
  have hh := wide hd
  unfold side at hh
  have hl : 28 * 2^d ≤ (2^d)^2 := by nlinarith
  rw [Library.extra,Library.edges,show 4*d/2 = d*2 by omega,
    show (4*d+1)/2 = d*2 by omega,show (4*d+3)/4 = d by omega,pow_mul,width,side]
  omega

theorem shared (f : BooleanFunction n) (hd : 5 ≤ d) :
    Bound (cells f (4*d)) {f} 1 (area d + 3*width d) :=
  (Library.upper f (4*d)).mono Set.Subset.rfl le_rfl
    (Nat.add_le_add (area_eq _).ge (triple hd))

theorem floor (hd : 5 ≤ d) {V : Table (n+4*d) (4*d)} (h : Regular V) :
    4*(area d:ℝ) + width d ≤ 4*maximumPrice (Set.range V) := by
  have hm := h.price_root (by omega)
  have ha : (area d:ℝ) = (2:ℝ)^(4*d) := by rw [area_eq,Nat.cast_pow,Nat.cast_ofNat]
  rw [← area_eq,← ha] at hm
  have he : width d ≤ Nat.sqrt (2*area d) := Nat.le_sqrt.mpr
    (by rw [← sq,width_sq]; omega)
  have hh : 4*(4*d)+1 ≤ width d := by
    have h₁ := wide hd
    have h₂ : d < side d := Nat.lt_two_pow_self
    unfold width
    nlinarith
  have hu : (width d:ℝ) ≤ Nat.sqrt (2*area d) := by exact_mod_cast he
  have hv : 4*((4*d:ℕ):ℝ)+1 ≤ width d := by exact_mod_cast hh
  linarith

end Excess

end Cells

end QGCT.Gap.Tuple