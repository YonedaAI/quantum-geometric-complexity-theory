module

public import QGCT.Masking.QuerySignalMinimal

/-!
# Powered measurements realized by local factors over finite fields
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

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField PowerSeries
open scoped PowerSeries.WithPiTopology

variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- First nonconstant coefficient at a place of degree c in the degree-2c extension. -/
def firstGap (c : ℕ) [NeZero c] (P : Place K) (f g : BooleanFunction n)
    (xs : Fin d → BitString n) : ℝ :=
  let H := quadratic_step K p c
  let h : 2 ∣ Nat.card H := (step_card K p c).symm ▸ dvd_refl _
  let _ := Fintype.ofFinite (Gal(Extension K p (2*c) / K) ⧸ H)
  let s := CosetSection.chosen H
  ‖coeff (degree P) (probeFactor h s (Magnitude.tuple f xs) P) -
    coeff (degree P) (probeFactor h s (Magnitude.tuple g xs) P)‖ / (2^n)^c

theorem firstGap_eq (c : ℕ) [NeZero c] (P : Place K) (hP : degree P = c)
    (f g : BooleanFunction n) (xs : Fin d → BitString n) :
    firstGap K p c P f g xs = |normalized f xs ^ c - normalized g xs ^ c| := by
  let H := quadratic_step K p c
  let h : 2 ∣ Nat.card H := (step_card K p c).symm ▸ dvd_refl _
  let _ := Fintype.ofFinite (Gal(Extension K p (2*c) / K) ⧸ H)
  let s := CosetSection.chosen H
  have hi : Nat.gcd H.index (degree P) = c := by
    rw [hP,show H.index = c from step_index K p c,Nat.gcd_self]
  have hh : Magnitude.active H P := by
    rw [Magnitude.active,hi,hP,Nat.div_self (NeZero.pos c)]
    exact odd_one
  have hu := Mixed.active_gap h s s hh f g xs
  rw [hi] at hu
  rw [firstGap,discrepancy]
  exact congrArg (· / ((2:ℝ)^n)^c) hu

/-- One selected degree-(c+1) place per positive power. -/
def factors (P : ℕ → Place K) (W : Schedule) (E : Gauge) : Magnitude.Tests :=
  fun n f g => ∀ d c, c+1 ∈ W n d → ∀ xs : Fin d → BitString n,
    firstGap K p (c+1) (P c) f g xs ≤ E n d (c+1)

theorem select_degrees (K : Type*) [Field K] [Fintype K] (p : ℕ)
    [Fact p.Prime] [CharP K p] : ∃ P : ℕ → Place K, ∀ c, degree (P c) = c+1 := by
  choose P hP using fun c => degree_place_exists K p (Nat.succ_pos c)
  exact ⟨P,hP⟩

theorem factors_eq (P : ℕ → Place K) (hP : ∀ c, degree (P c) = c+1)
    (he : ∀ n d, 0 ∈ W n d → 0≤E₀ n d 0) :
    factors K p P W E₀ = ReadsAt W E₀ := by
  funext n f g
  apply propext
  constructor
  · intro h d c hc xs
    cases c with
    | zero => simpa using he _ _ hc
    | succ c => rw [← firstGap_eq K p _ _ (hP c)];exact h d c hc xs
  intro h d c hc xs
  rw [firstGap_eq K p _ _ (hP c)]
  exact h _ _ hc xs

theorem arithmetic_extremes (P : ℕ → Place K) (hP : ∀ c, degree (P c) = c+1)
    (h : Bracketed M V₀ e r) (hr : r≤1) (hα : 0<α) (hl : α<1) (ha : Base A)
    (hw : EvenCap W) (he : ∀ n d c, c ∈ W n d → 0≤E₀ n d c)
    (hv : ∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ V₀ n)
    (hε : ∀ᶠ n in atTop, 0≤e n ∧ e n*2^width α n ≤ 1)
    (hd : Coverage A (paidDepth V₀ r)) :
    DepthClassification α A r (pair (factors K p P W E₀) M)
      (Fits A (sensitivity W E₀ r V₀ e)) := by
  rw [factors_eq K p P hP (fun n d => he n d 0)]
  apply minimal_law h _ hα hl ha hw (Eventually.of_forall he) hv hε hd
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · exact dense_cloud_zero hα hl
  exact dense_cloud_one hα hl

end Coherent.Quotients.Fusion

end QGCT.Masking
