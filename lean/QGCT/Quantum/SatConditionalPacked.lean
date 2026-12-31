module

public import QGCT.Quantum.SatConditionalRouting

/-!
# Conditional information on arbitrary retained odd translations
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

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

variable [Fintype I]

variable {X Z : Type*} [Fintype X] [Fintype Z]
    {D : Process (BitString n) X Z}
variable {J : Type*} [Fintype J] {v : J → BitString n} {r : J → ℝ}

/-- An unconditional law for the unrestricted DAG. Hold arbitrary public
information fixed and count all retained odd translations. The actual
shared transcript must supply the missing conditional information. -/
theorem packed_dag (hr : OddPacking v r) (hp : Projection e)
    (hc : response C e = parity n) (θ : BitString n → I) :
    retained θ v r ^ 2 ≤ reads C e * conditional (record C e (roots C)) θ := by
  have hw : Residual (translated θ v r) θ (response C e) := by rw [hc]; exact hr.residual _
  rw [retained_eq,← fresh_ones]
  exact shared_output hw hp _

omit [Fintype X] in
theorem packed_input (hr : OddPacking v r) (hp : Projection e)
    {D : Process (BitString n) (Fin L) Z} (hq : ∀ t < T, D.oracle t = e)
    (hu : D.Public (controls θ C e (roots C)) T) (hg : D.Decides T (parity n)) :
    (max 0 (retained θ v r - 36*T))^2 ≤
      reads C e * conditional (record C e (roots C)) θ := by
  rw [retained_eq,← fresh_ones]
  refine le_trans ?_ (controlled_input (hr.residual θ) hp hq hu hg _)
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub (le_abs_self _) le_rfl)) _

theorem packed_wires (hr : OddPacking v r) (hp : Projection e)
    (ha : Route D θ C e (signals C) T) (hg : D.Decides T (parity n)) :
    (max 0 (retained θ v r - 36*T*Real.sqrt (max 1 (reads C e):ℕ)))^2 ≤
      paid C e (signals C) * conditional (record C e (signals C)) θ := by
  rw [retained_eq,← fresh_ones]
  refine le_trans ?_ (routed_signals (hr.residual θ) hp ha hg _)
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub (le_abs_self _) le_rfl)) _

variable {u : ℕ}

lemma all_hidden (π : Layout n k u) :
    retained (π.view false) (π.mask false) (fun _ => 1) = 2 * k := by
  rw [retained_full π.hidden,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,mul_one]
  push_cast
  ring

theorem layout_dag (π : Layout n k u) (hp : Projection e)
    (hc : response C e = parity n) :
    (2*(k:ℝ))^2 ≤ reads C e * conditional (record C e (roots C)) (π.view false) := by
  rw [← all_hidden π]
  exact packed_dag (π.packing false) hp hc _

omit [Fintype X] in
theorem layout_input (π : Layout n k u) (hp : Projection e)
    {D : Process (BitString n) (Fin L) Z} (hq : ∀ t < T, D.oracle t = e)
    (hu : D.Public (controls (π.view false) C e (roots C)) T)
    (hg : D.Decides T (parity n)) :
    (max 0 (2*(k:ℝ) - 36*T))^2 ≤
      reads C e * conditional (record C e (roots C)) (π.view false) := by
  rw [← all_hidden π]
  exact packed_input (π.packing false) hp hq hu hg

theorem layout_wires (π : Layout n k u) (hp : Projection e)
    (ha : Route D (π.view false) C e (signals C) T) (hg : D.Decides T (parity n)) :
    (max 0 (2*(k:ℝ) - 36*T*Real.sqrt (max 1 (reads C e):ℕ)))^2 ≤
      paid C e (signals C) * conditional (record C e (signals C)) (π.view false) := by
  rw [← all_hidden π]
  exact packed_wires (π.packing false) hp ha hg

end QGCT.Quantum.SatConditional
