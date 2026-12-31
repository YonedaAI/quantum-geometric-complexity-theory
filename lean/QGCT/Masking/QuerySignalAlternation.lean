module

public import QGCT.Masking.QuerySignalExactLaw

/-!
# Intermittent channels and the exact polynomial comparison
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

variable {e' : ℕ → ℝ}

def Subfull (A : ℕ → ℕ) := ∀ d, ∀ᶠ n in atTop, A n ^ d < 2^n

def Alternates (A : ℕ → ℕ) (W : Schedule) (r : ℕ) (e V e' : ℕ → ℝ) :=
  ∃ d : ℕ, ∀ᶠ n in atTop,
    (Present W r n ∧ e n*2^n ≤ (A n:ℝ)^d) ∨ e' n*2^n ≤ (A n:ℝ)^d * V n

theorem sensitivity_iff (ha : Base A) (hf : Subfull A) (hw : Free.Window W)
    (he : ∀ᶠ n in atTop, 0≤e n) (hv : ∀ᶠ n in atTop, 0<V₀ n) :
    Fits A (sensitivity W (commonGauge e) r V₀ e') ↔ Alternates A W r e V₀ e' := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨D,hD,hu⟩ := hw
    have hh : Fits A (fun n => A n ^ d) := ⟨d,Eventually.of_forall fun _ => le_rfl⟩
    have hB := (ha.poly (show PolynomiallyBounded (fun n => D n+1) by fun_prop)).mult
      (ha.apply hh (show PolynomiallyBounded (fun x => x+1) by fun_prop))
    obtain ⟨l,hl⟩ := ha.apply hB (show PolynomiallyBounded (fun x => x+1) by fun_prop)
    refine ⟨l,?_⟩
    filter_upwards [hd,hu,he,hv,hl,hf l,hf d] with n hn ht he' hv' hh h₁ h₂
    rcases min_le_iff.mp hn with hp|hq
    · left
      have hx : Present W r n := by
        by_contra h
        rw [absent_allowance h] at hp
        exact h₂.not_ge hp
      refine ⟨hx,?_⟩
      have hr := raw_permitted (r:=r) (W:=W) he' (fun _ _ _ hc => (ht _ _ hc (Nat.succ_pos _)).2)
      have hj := (Nat.lt_mul_div_succ (rawAllowance e n) (Nat.succ_pos (D n))).trans_le
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hr.trans hp) 1))
      have hk := hj.trans_le ((Nat.le_succ _).trans hh)
      unfold rawAllowance at hk
      have hu := (min_lt_iff.mp hk).resolve_right (not_lt.mpr h₁.le)
      apply (Nat.lt_floor_add_one _).le.trans
      exact_mod_cast hu
    right
    have hx : A n^d+1 ≤ A n^l := (Nat.le_mul_of_pos_left _
      (Nat.succ_pos (D n))).trans ((Nat.le_succ _).trans hh)
    rw [← div_le_iff₀ hv']
    apply (Nat.lt_floor_add_one _).le.trans
    have hw' := Nat.cast_le (α:=ℝ) |>.mpr ((Nat.add_le_add_right hq 1).trans hx)
    unfold rawError at hw'
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] using hw'
  rintro ⟨d,hd⟩
  refine ⟨d,?_⟩
  filter_upwards [hd,he,hv] with n hn he' hv'
  rcases hn with ⟨hp,hu⟩|hu
  · apply (min_le_left ..).trans
    apply (allowance_raw he' hp).trans
    apply (min_le_left ..).trans
    exact Nat.floor_le_of_le (by simpa using hu)
  apply (min_le_right ..).trans
  apply Nat.floor_le_of_le
  rw [Nat.cast_pow,div_le_iff₀ hv']
  exact hu

theorem metered_precision (h : CloudAt α r) (hα : 0<α) (hl : α<1) (ha : Base A)
    (hf : Subfull A) (hw : Free.Window W) (he : ∀ᶠ n in atTop, 0≤e n)
    (hv : ∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ V₀ n)
    (hε : ∀ᶠ n in atTop, 0≤e' n ∧ e' n*2^width α n ≤ 1)
    (hc : Coverage A (paidDepth V₀ r)) :
    DepthClassification α A r (pair (ReadsAt W (commonGauge e)) (metered V₀ e'))
      (Alternates A W r e V₀ e') :=
  (metered_law h hα hl ha (evenCap_window hw) (NonnegOn.common _ he) hv hε hc).iff
    (sensitivity_iff ha hf hw he (hv.mono fun _ hn =>
      lt_of_lt_of_le (by exact_mod_cast thresholdFee_pos r) hn))

end Coherent.Quotients.Fusion

end QGCT.Masking
