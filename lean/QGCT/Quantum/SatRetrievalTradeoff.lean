module

public import QGCT.Quantum.SatRetrievalLoss

/-!
# Reused gate shattering and quantum memory versus circuit reads
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatRetrieval

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

variable {V B₀ : Type} [Fintype V] [Fintype B₀] [DecidableEq B₀]

variable {P₀ : Memory C n s I J V B₀} {u : ℕ}

open SatConditional

lemma gate_price (π : Layout n k r) (hp : Projection e) (hc : response C e = parity n) :
    (2*(k:ℝ))^2 ≤ reads C e *
      (conditional (record C e (signals C)) (π.view false) + 1) := by
  have hh := layout_forecast π hp hc (f:=fun _ _ => 0) (fun _ _ _ _ _ => rfl)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (min_le_left _ _) _) (Nat.cast_nonneg _))

lemma high_entropy (π : Layout n k r) (hp : Projection e) (hc : response C e = parity n)
    (h : reads C e * (2*t+b+1) < (2*k)^2) :
    (↑(2*t+b):ℝ) < conditional (record C e (signals C)) (π.view false) := by
  by_contra! h'
  have ht := (gate_price π hp hc).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left h' _) (Nat.cast_nonneg _))
  exact h.not_ge (by exact_mod_cast ht)

/-- A common test cell and pattern representatives defeat every
small readout. The helper may include the correct SAT answer. -/
theorem independent (π : Layout n k r) (hp : Projection e) (hc : response C e = parity n)
    (hb : Budget (π.view false) σ b) (hs : 2*(shared C).card ≤ t*2^q)
    (ht : q*(36*s) ≤ t) (h : reads C e * (2*t+b+1) < (2*k)^2) :
    ∃ D : Free C e (π.view false) σ, t < q*D.size ∧ ∀ (V B₀ : Type) [Fintype V] [Fintype B₀]
      [DecidableEq B₀] (P₀ : Memory C n s (Record k r) J V B₀), ¬D.Above P₀ (1/3) :=
  blind hb (narrow_shared hs) ht (high_entropy π hp hc h)

theorem communication (π : Layout n k r) (hp : Projection e) (hc : response C e = parity n)
    (hb : Budget (π.view false) σ b) (hs : 2*(shared C).card ≤ t*2^q)
    {P₀ : Memory C n s (Record k r) J V B₀}
    (ht : q*(36*s) ≤ t) (hr : Reliable e (π.view false) σ P₀) :
    (2*k)^2 ≤ reads C e * (2*t+b+1) := by
  by_contra! h
  exact (high_entropy π hp hc h).not_ge (memory_cap hb (narrow_shared hs) ht hr)

theorem degraded (π : Layout n k r) (hp : Projection e) (hc : response C e = parity n)
    (hb : Budget (π.view false) σ b) (hs : 2*(shared C).card ≤ t*2^q)
    {P₀ : Memory C n s (Record k r) J V B₀}
    (ht : q * max (144*s) (12*u) ≤ t) (hr : Lossy e (π.view false) σ P₀ u) :
    (2*k)^2 ≤ reads C e * (2*t+b+1) := by
  by_contra! h
  exact (high_entropy π hp hc h).not_ge (lossy_cap hb (narrow_shared hs) ht hr)

theorem preprocessing (π : Layout n k r) (hp : Projection e)
    (he : ∀ x, Table L (e x) = parity n x)
    (hb : Budget (π.view false) σ b) (hs : 2*(shared C).card ≤ t*2^q)
    {P₀ : Memory C n s (Record k r) J V B₀}
    (ht : q*(36*s) ≤ t) (hr : Reliable e (π.view false) σ P₀)
    {Z : Type} [Fintype Z] {B : (Record k r × (↥(signals C) → Bool)) → BitAlgorithm L Z}
    (hd : Decides e (controls (π.view false) C e (signals C)) B T (Table L) (1/3)) :
    (2*k - 36*T)^2 ≤ paid C e (signals C) * (2*t+b) := by
  have hh := shared_queries π hp he (f:=fun _ _ => 0) (fun _ _ _ _ _ => rfl) hd
  have hi := hh.trans (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (memory_cap hb (narrow_shared hs) ht hr)) (Nat.cast_nonneg _))
  rcases le_total (2*k) (36*T) with h|h
  · simp [Nat.sub_eq_zero_of_le h]
  have ht : 0 ≤ 2*(k:ℝ)-36*T := sub_nonneg.mpr (by exact_mod_cast h)
  rw [max_eq_right ht] at hi
  exact_mod_cast hi


end QGCT.Quantum.SatRetrieval
