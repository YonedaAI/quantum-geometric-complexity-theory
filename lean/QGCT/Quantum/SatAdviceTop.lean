module

public import QGCT.Quantum.SatAdviceResidual

/-!
# Reliable recovery despite arbitrary gate deletion and a known SAT answer
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdvice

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
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional SatAdaptive Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ} {decoder : Pins C → BitString n → POVM Bool (D × Y)}
    {lo hi : ℝ}

/-- Advice reveals the correct SAT output and the exact values of
any set of deleted observations. -/
def deleted (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (x : BitString n) :=
  (record C e P x,Table L (e x))

theorem deletion (π : Layout n k r) (hp : Projection e)
    (he : ∀ x, Table L (e x) = parity n x) (hC : ComputesSAT C) (P : Finset (Pins C))
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (π.view false x,deleted C e P x)))
    (hc : OnDemand C e (signals C) (fun x => (π.view false x,deleted C e P x)) decoder)
    (hd : Reliable C e ρ decoder (signals C \ P)) :
    (2*(k:ℝ))^2 ≤ (2*C.size+1) * (18 * Real.log 2 * ((P.card+1) + 2*s) + 1) := by
  have hz : Determines C e (signals C) (signals C \ P)
      (fun x => (π.view false x,deleted C e P x)) := by
    intro w hw hn x y h
    have hP : w ∈ P := by_contra fun ha => hn (mem_sdiff.mpr ⟨hw,ha⟩)
    have hr : record C e P x = record C e P y := congrArg (fun z => z.2.1) h
    exact congrFun hr ⟨w,hP⟩
  have hb : Fintype.card ((↥P → Bool) × Bool) ≤ 2^(P.card+1) := by
    simp [pow_succ]
  simpa only [Nat.cast_add,Nat.cast_one] using reliable π hp (hC.response_eq he) hρ hs hr hc hz hd hb

/-- A single fixed projection works for arbitrary side labels, gates,
prior entanglement and adaptive readout measurements. -/
theorem sat_advice (hl : 78000 ≤ L) :
    ∃ (n k r : ℕ) (π : Layout n k r) (e : BitString n → BitString L),
      0 < k ∧ n = 6*k+r ∧ r < 6 ∧ L ≤ 13000*n ∧ Projection e ∧
      (∀ x, Table L (e x) = parity n x) ∧
      ∀ (C : Circuit signature L 1) (J : Type) [Fintype J] (σ : BitString n → J)
        (D Y : Type) [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] (s : ℕ)
        (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
        (decoder : Pins C → BitString n → POVM Bool (D × Y)),
        (∀ x, IsDensityMatrix (ρ x)) → Fintype.card D ≤ 2^s →
        Private ρ (fun x => (π.view false x,σ x)) →
        OnDemand C e (signals C) (fun x => (π.view false x,σ x)) decoder →
        (ComputesSAT C → (2*(k:ℝ))^2 ≤ reads C e *
          (budget C e (signals C) (π.view false) σ ρ decoder (fun _ => 1) s + 1)) ∧
        (∀ (Z : Type) [Fintype Z] (B : (Record k r × (↥(signals C) → Bool)) → BitAlgorithm L Z)
            (T : ℕ),
          Decides e (controls (π.view false) C e (signals C)) B T (Table L) (1/3) →
          (max 0 (2*(k:ℝ) - 36*T))^2 ≤ paid C e (signals C) *
            budget C e (signals C) (π.view false) σ ρ decoder (fun _ => 1) s) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection (show 6740 ≤ L by omega)
  obtain ⟨π⟩ := has_layout n
  refine ⟨n,n/6,n%6,π,e,by omega,by omega,by omega,hn,hp,he,?_⟩
  intro C J _ σ D Y _ _ _ _ s ρ decoder hρ hs hr hc
  exact ⟨fun h => layout π hp (h.response_eq he) hρ hs hr hc,
    fun _ _ _ _ h => shared_queries π hp he hρ hs hr hc h⟩


end QGCT.Quantum.SatAdvice
