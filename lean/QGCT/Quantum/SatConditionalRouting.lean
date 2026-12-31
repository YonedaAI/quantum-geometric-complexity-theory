module

public import QGCT.Quantum.SatConditionalMixed

/-!
# Publicly routed probes to the original shared DAG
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
/-- Routing itself may depend on the public data and on all the
supplied gate values. The remaining queries are coherent. -/
structure Route (D : Process (BitString n) X Z)
    (θ : BitString n → I) (C : Circuit signature L 1)
    (e : BitString n → BitString L) (R : Finset (Pins C)) (T : ℕ) : Prop where
  publicData : D.Public (controls θ C e R) T
  select : ∀ t < T, ∀ a, ∃ s : (I × (↥R → Bool)) → Pins C, ∀ x,
    D.oracle t x a = observe C e (s (controls θ C e R x)) x

omit [Fintype I] in
theorem Route.cap (h : Route D θ C e R T) (hp : Projection e)
    (hm : ∀ w, debit C e R w ≤ M) : Uniform D (controls θ C e R) M T := by
  intro t ht a i
  obtain ⟨s,hs⟩ := h.select t ht a
  obtain ⟨F,hF,hx⟩ := wire_offer (C:=C) (R:=R) hp (fun _ => s i) i.2
  refine ⟨F,hF.trans (hm _),?_⟩
  intro x h
  have he := mem_block.mp h
  have hz : record C e R x = i.2 := congrArg Prod.snd he
  simp only [hs x,he]
  exact hx x (mem_block.mpr hz)

theorem routed_roots (hw : Residual W θ h) (hp : Projection e)
    (ha : Route D θ C e (roots C) T) (hg : D.Decides T h)
    (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T*Real.sqrt (max 1 (reads C e):ℕ)))^2 ≤
      reads C e * fresh p (record C e (roots C)) θ :=
  controlled_roots hw hp (ha.cap hp (debit_bound C e)) ha.publicData hg p

lemma signal_cost (C : Circuit signature L 1) (e : BitString n → BitString L) :
    ∑ w ∈ signals C, cost C e (signals C) w = paid C e (signals C) := by
  rw [paid,← sum_filter]
  have he : (univ.filter fun g : Fin C.size => Wire.gate g ∈ signals C) = shared C := by
    ext g
    simp [signals]
  rw [he]
  exact sum_image (fun _ _ _ _ h => Wire.gate.inj h)

/-- Supply exactly the shared gates. The output remains hidden unless
it is itself reused. The record pays only its own segment cost. -/
theorem routed_signals (hw : Residual W θ h) (hp : Projection e)
    (ha : Route D θ C e (signals C) T) (hg : D.Decides T h)
    (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T*Real.sqrt (max 1 (reads C e):ℕ)))^2 ≤
      paid C e (signals C) * fresh p (record C e (signals C)) θ := by
  rw [← signal_cost]
  exact controlled hw hp Subset.rfl (fun _ h he => (he h).elim)
    (ha.cap hp (shared_price Subset.rfl)) ha.publicData hg p

end QGCT.Quantum.SatConditional
