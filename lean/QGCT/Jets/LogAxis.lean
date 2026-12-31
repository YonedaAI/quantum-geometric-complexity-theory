module

public import QGCT.Jets.Reflection
public import QGCT.Jets.Independence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Algebraic independence of consecutive moments

The labels are the moment bases, and the exponents are minus their
logarithms. A hypothetical recurrence can involve arbitrary products
of arbitrary fixed shifts, starting after any finite transient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Real

variable {g p : ℕ → ℝ}

def height (g : ℕ → ℝ) := 1 - log (g 0)
def reflect (g : ℕ → ℝ) (k : ℕ) := 1 - (-log (g k))/height g

theorem Ladder.neg_log (h : Ladder g) (hg : ∀ k, 0 < g k) (k : ℕ) :
    log (g k) < 0 :=
  (log_le_sub_one_of_pos (hg k)).trans_lt (sub_neg.mpr (h.hi k))

theorem Ladder.reflected (h : Ladder g) (hg : ∀ k, 0 < g k) :
    Ladder (reflect g) := by
  have hC : 0 < height g := by unfold height; linarith [h.neg_log hg 0]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    unfold reflect
    exact sub_lt_sub_left (div_lt_div_of_pos_right
      (neg_lt_neg (log_lt_log (hg _) (h.mono hij))) hC) _
  · intro k
    rw [reflect,sub_nonneg,div_le_iff₀ hC,one_mul,height]
    have h₀ := log_le_log (hg 0) (h.mono.monotone (Nat.zero_le k))
    linarith
  · intro k
    exact sub_lt_self _ (div_pos (neg_pos.mpr (h.neg_log hg _)) hC)
  · have hh := ((h.limit.log one_ne_zero).neg.div_const (height g)).const_sub 1
    unfold reflect
    simpa only [log_one,neg_zero,zero_div,sub_zero] using hh

def Ladder.logAxis (h : Ladder g) (hg : ∀ k, 0 < g k) : Axis :=
  reflectAxis (fun k => -log (g k)) (fun k => (neg_pos.mpr (h.neg_log hg k)).le)
    (reflect g) (h.reflected hg).approach (height g) (fun _ => rfl)

def moments (p g : ℕ → ℝ) (n : ℕ) := ∑' k, p k * g k ^ n
def shifts (u : ℕ → ℝ) (m r : ℕ) := u (m+r)

theorem snapshot_log (h : Ladder g) (hg : ∀ k, 0 < g k) (p : ℕ → ℝ) (n : ℕ) :
    snapshot p g (h.logAxis hg) n = shifts (moments p g) n := by
  funext r
  unfold snapshot samples shifts moments
  apply tsum_congr
  intro j
  change coeff p g r j * exp (- -log (g j))^n = _
  rw [neg_neg,exp_log (hg _),coeff,pow_add]
  ring

theorem Law.no_recurrence (h : Law p g) (hp : ∀ k, 0 < p k) (hg : ∀ k, 0 < g k)
    (q : MvPolynomial ℕ ℝ)
    (he : ∀ᶠ n in atTop, MvPolynomial.eval (shifts (moments p g) n) q = 0) : q = 0 := by
  apply h.axis_zero (h.toLadder.logAxis hg) hp (ordinary_rich h.mono.injective)
  simpa only [snapshot_log] using he

end QGCT.Jets
