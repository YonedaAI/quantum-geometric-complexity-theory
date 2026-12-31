module

public import QGCT.Jets.Readout
public import QGCT.Comparison.Undecidable

/-!
# Correlations of a single uniform family of polynomial-time projections

The same fixed state and the same generator read out a switch
controlled by a finite simulation. Every bit of the local observable
is computable in polynomial time, including the program as input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral QGCT.Jets
open scoped Topology

namespace QGCT.Comparison

open Turing.MultiTapeTM.Universal
open scoped InnerProductSpace ENNReal

namespace Switch


variable (s : Bool) (i : ℕ) (d : Word)

def L (w : Word) := if seen d (time w) then level s i w else 0
def onGrid (j : ℕ) := L s i d (word j)
def value (j : ℕ) := frequency (onGrid s i d j)
def op := probe s (detect (live i d))
def F : Operator := -(op s i d * op s i d)
def stream (n : ℕ) := moment mass (value s i d) n

theorem score_fixed_tail (x : Word) : (swap ports x).tail = x.tail := by
  cases x <;> simp [flip]

theorem square (x : Word) :
    (weight (strength s x) *
     ((detect (live i d)).value (swap ports x) - (detect (live i d)).value x))^2 =
      frequency (L s i d x.tail) := by
  by_cases ht : seen d (time x.tail) = true
  · have he (y : Word) (hy : seen d (time y.tail) = true) :
        (detect (live i d)).value y = (detect (mask i)).value y := by
      simp [detect_value,live,triggered,mask,hy]
    rw [he x ht,he _ (by rwa [score_fixed_tail])]
    simpa only [eigen,L,ht,ite_true] using indicator_square s i x
  have hh : seen d (time (swap ports x).tail) ≠ true := by rwa [score_fixed_tail]
  simp [L,detect_value,live,triggered,ht,hh]

theorem apply_op (v : Hilbert) (x : Word) :
    F s i d v x = (frequency (L s i d x.tail) : ℂ) * v x := by
  change -(op s i d (op s i d v) x) = _
  unfold op
  rw [probe_apply,probe_apply,score_fixed,swap_twice,← square]
  push_cast
  ring

theorem power (n : ℕ) (v : Hilbert) (x : Word) :
    (F s i d ^ n) v x = (↑((frequency (L s i d x.tail))^n) : ℂ) * v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change F s i d ((F s i d ^ n) v) x = _
    rw [apply_op,ih,Complex.ofReal_mul,mul_assoc]

theorem measured (n : ℕ) :
    ⟪state,(F s i d ^ n) state⟫_ℂ = ↑(stream s i d n) := by
  rw [lp.inner_eq_tsum,← (port_injective ports false).tsum_eq]
  · rw [stream,moment,Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    rw [power,RCLike.inner_apply]
    change (↑(value s i d j ^ n) : ℂ) * amp (ports (j,false)) *
      starRingEnd ℂ (amp (ports (j,false))) = _
    rw [amp_port,Complex.conj_ofReal,mul_assoc,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (mass_pos _).le,← Complex.ofReal_mul,mul_comm]
  intro x hx
  by_contra h
  apply hx
  change ⟪amp x,_⟫_ℂ = 0
  rw [amp,ite_eq_right h,inner_zero_left]

end Switch
end QGCT.Comparison
