module

public import QGCT.Masking.QuerySignalPeak

/-!
# Two types of parity experiments at extreme charges
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

variable {V₀ : ℕ → ℝ}

theorem slot_budget (s : Slot n) (b : Bool) :
    Cycles.Budget 1 1 (fun f : BooleanFunction n => (sign (value s f b):ℂ)) := by
  cases hs : s b with
  | none =>
    simpa [Coherent.value,hs,sign] using Cycles.Budget.const (n:=n) 1 1
  | some a =>
    simpa [Coherent.value,addr,hs] using Cycles.Budget.term (show 1≤1 from le_rfl)
      (fun _ => a) 1

theorem phase_budget (s : Plan n) (t : ℕ) :
    Cycles.Budget (2*t) 1 (fun f => ((∏ j ∈ range t, phase (s j) f:ℝ):ℂ)) := by
  induction t with
  | zero => simpa using Cycles.Budget.const (n:=n) 0 1
  | succ t ih =>
    have hu := (slot_budget (s t) false).mul (slot_budget (s t) true)
    simpa [phase,prod_range_succ,Nat.mul_succ] using ih.mul hu

theorem parity_budget (s : Plan n) (t : ℕ) : Cycles.AcceptanceBudget (Cycles.parityTest s t) 1 := by
  have hh := (Cycles.Budget.const (n:=n) (2*t) (1/2)).add ((phase_budget s t).scalar (1/2))
  rw [show ‖(1/2:ℂ)‖ + 1*‖(1/2:ℂ)‖ = 1 by norm_num] at hh
  unfold Cycles.AcceptanceBudget
  convert hh using 1
  funext f
  have hu : 2 * (Cycles.parityTest s t).accept f = 1 + ∏ j ∈ range t, phase (s j) f :=
    run_prob s f t
  have hv := congrArg Complex.ofReal hu
  push_cast at hv ⊢
  linear_combination (norm := ring) hv/2

def PlanRead (f g : BooleanFunction n) (c t : ℕ) (ε : ℝ) :=
  ∀ s : Plan n, |Cycles.observed (Cycles.parityTest s t) f c -
      Cycles.observed (Cycles.parityTest s t) g c|/(2^n)^c ≤ ε

theorem PlanRead.near (h : PlanRead f g c t (ε/2)) :
    Near f g c (2*t) ε := by
  have hh : Cycles.Outcomes (fun E : Experiment n t => ∃ s, E = Cycles.parityTest s t)
      f g c (ε/2) := by
    rintro _ ⟨s,rfl⟩
    exact h s
  rw [near_iff]
  convert hh.close (fun s _ => ⟨s,rfl⟩) (le_refl (2*t)) using 1
  ring

def extremes (V e : ℕ → ℝ) (r : ℕ) : Magnitude.Tests := fun n f g =>
  PlanRead f g (peak V r n) (2^r) (e n/2) ∧
    PlanRead f g 1 (2^r*paidDepth V r n) (e n/2)

theorem extremes_see (V e : ℕ → ℝ) (r : ℕ) : Stronger (extremes V e r) (TwoReadings V e r) := by
  refine Eventually.of_forall fun _ _ _ h => ?_
  unfold TwoReadings
  rw [pow_succ',mul_assoc]
  exact ⟨h.1.near,h.2.near⟩

theorem metered_extremes (hv : ∀ᶠ n in atTop, 0≤V₀ n) (e : ℕ → ℝ) (r : ℕ) :
    Stronger (metered V₀ (fun n => e n/2)) (extremes V₀ e r) := by
  filter_upwards [hv] with n hn
  intro f g h
  constructor
  · intro s
    apply h.effect _ _ _ _ (parity_budget ..)
    rw [mul_one,Nat.cast_pow,Nat.cast_ofNat]
    exact peak_cost hn r
  intro s
  have hh : paidDepth V₀ r n ≤ peak V₀ r n := min_le_right ..
  apply h.effect _ _ _ _ (parity_budget ..)
  rw [mul_one,Nat.cast_one,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans _ (peak_cost hn r)
  rw [← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh)
    (by norm_num)) (by positivity)

end Coherent.Quotients.Fusion

end QGCT.Masking
