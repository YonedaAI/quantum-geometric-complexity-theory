module

public import QGCT.Relay.Fiber
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Arbitrarily large mixed classical labels under uniform separation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

open Filter ComputableInPolyTime

def quota (a d m : ℕ) := a*(width m+1)^d

theorem quota_time (a d : ℕ) :
    ComputableInPolyTime (quota a d) encUnary encUnary := by
  have hw : ComputableInPolyTime (fun m : ℕ => width m + 1) encUnary encUnary := by
    unfold width
    fun_prop
  exact unary_mul' (const a) ((unary_pow d).comp hw)

theorem quota_bound (a d : ℕ) : ∀ᶠ m in atTop, 2*quota a d m+1 < 2^m := by
  apply PolynomiallyBounded.eventually_lt_two_pow (f:=fun m => 2*quota a d m+1)
  unfold quota width
  fun_prop

theorem abundant (h : YonedaAI.UniformGoal) {f : Word → Bool}
    (hf : ComputableInPolyTime f encBits encBool) (a d N : ℕ) :
    ∃ m, N ≤ m ∧ 2*quota a d m+1 < 2^m ∧ Mixed f m (quota a d m) := by
  let B := {x | probe (quota a d) f x = true}
  have hb : B ∈ P encBits := mem_P.mpr ⟨_,probe_time (quota_time ..) hf,fun _ => Iff.rfl⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (quota_bound a d)
  obtain ⟨x,hx,hh⟩ := wrong_long h hb (max M (max N 2))
  exact ⟨x.length,by omega,hM x.length (by omega),many (by omega) hh⟩
end QGCT.Relay
