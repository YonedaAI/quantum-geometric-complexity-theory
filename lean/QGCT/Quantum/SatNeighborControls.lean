module

public import QGCT.Quantum.SatNeighborRaw
public import QGCT.Quantum.SatFlowResidual

/-!
# Side information from real shared gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {b c d a z p m n L k : ℕ}

variable {I K : Type} {f : BitString n → K} {θ : BitString n → I}
    {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {e : BitString n → BitString L} {T : ℕ} {δ : ℝ}
variable {C : Circuit signature L 1} {R P : Finset (Pins C)} [Fintype I]

/-- Extra controls can be supplied in the form of any selected circuit
signals, with no obligation for this preprocessing circuit to decide SAT. -/
def controls (θ : BitString n → I) (C : Circuit signature L 1)
    (e : BitString n → BitString L) (R : Finset (Pins C)) :=
  fun x => (θ x,record C e R x)

lemma drift_controls (θ : BitString n → I) (C : Circuit signature L 1)
    (e : BitString n → BitString L) (R : Finset (Pins C)) :
    drift (controls θ C e R) ≤ drift θ + internal (record C e R) θ := by
  refine (drift_split _ θ).trans_eq ?_
  have he (i : I) : boundary (controls θ C e R) (block θ i) =
      boundary (record C e R) (block θ i) := by
    ext z
    simp only [mem_boundary,mem_block,controls,ne_eq,Prod.mk.injEq]
    grind
  simp only [internal,he]

/-- A numerical form reusable with input-dependent quantum advice. -/
lemma budget (hp : Projection e) (hs : P ⊆ R) (hz : Determines C e R P θ)
    {d q r : ℝ} (hr : 0 ≤ r) (h : (d - drift (controls θ C e R)) * r ≤ q) :
    (max 0 ((d - drift θ) * r - q)) ^ 2 ≤
      r ^ 2 * ((∑ w ∈ P, cost C e R w : ℕ) * conditional (record C e R) θ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (residual_law hp hs hz).1 (sq_nonneg _))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_left _ _)
  refine max_le (mul_nonneg hr (internal_nonneg _ _)) ?_
  have ht := mul_le_mul_of_nonneg_right (drift_controls θ C e R) hr
  linarith only [h,ht]

theorem selected_advice (hp : Projection e) (hs : P ⊆ R) (hz : Determines C e R P θ)
    {D : Process (BitString n) (Fin L) Z} (hq : ∀ t < T, D.oracle t = e)
    (hd : 0 ≤ δ) (hg : ∀ x y, f x ≠ f y → δ ≤ |D.accept T x - D.accept T y|)
    (ht : ∀ x y, controls θ C e R x = controls θ C e R y → D.test x = D.test y)
    (hu : ∀ t < T, ∀ x y, controls θ C e R x = controls θ C e R y →
      D.layer t x = D.layer t y) :
    (max 0 ((drift f - drift θ) * separation δ -
      (D.advice f (controls θ C e R) + 4 * T))) ^ 2 ≤
      separation δ ^ 2 * ((∑ w ∈ P, cost C e R w : ℕ) * conditional (record C e R) θ) :=
  budget hp hs hz (separation_nonneg _) (Process.projected hp hq hd hg ht hu)

/-- With a classical record and no further advice, the entire computation
between reads may be selected after observing the record for free. -/
theorem selected_queries (hp : Projection e) (hs : P ⊆ R) (hz : Determines C e R P θ)
    {B : _ → BitAlgorithm L Z} (hd : 0 ≤ δ) (hg : Gap e (controls θ C e R) B T f δ) :
    (max 0 ((drift f - drift θ) * separation δ - 4 * T)) ^ 2 ≤
      separation δ ^ 2 * ((∑ w ∈ P, cost C e R w : ℕ) * conditional (record C e R) θ) :=
  budget hp hs hz (separation_nonneg _) (gap_lower hp hd hg)

end QGCT.Quantum.SatNeighbor
