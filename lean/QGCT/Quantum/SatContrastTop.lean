module

public import QGCT.Quantum.SatContrastReadout

/-!
# A quantum capacity bound under arbitrary gate omissions on the SAT table
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatContrast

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

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

open SatAdaptive SatTrail Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {read : Pins C → BitString n → J → POVM Bool (D × Y)}

variable [Fintype J] [DecidableEq J]
    {δ : ℝ} {m : Pins C → BitString n → Bool}

theorem Covers.parity (h : Covers C e σ ρ F m δ) (hd : 0 ≤ δ)
    (hf : Schedule C e (signals C) t univ F)
    (hp : Projection e) (ht : 1 ≤ t) (hg : response C e = parity n)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) :
    (δ*n)^2 ≤ (cap C e univ t - depth C F * t) *
      (δ^2 * (1 + missSquare C e F m) + allowance σ s) := by
  have hb : 0 ≤ (cap C e univ t:ℝ) - depth C F * t :=
    average_nonneg.trans (le_sub_iff_add_le.mpr (hf.average_shared hp ht))
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (shared hf hp ht hg) (sq_nonneg δ)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.energy hd hf hp ht hρ hs hr]) hb

/-- Each requested internal signal has strictly greater minimum formula
cost than t conditional on true earlier replies. An omitted request may
nevertheless be included in all later histories at no information cost. -/
theorem sat_contrast (hl : 6740 ≤ L) :
    ∃ (n : ℕ) (e : BitString n → BitString L),
      L ≤ 13000*n ∧ Projection e ∧ (∀ x, Table L (e x) = parity n x) ∧
      ∀ (C : Circuit signature L 1) (t : ℕ) (F : BitString n → Finset (Pins C)),
        ComputesSAT C → 1 ≤ t → Schedule C e (signals C) t univ F →
        ∀ (J : Type) [Fintype J] [DecidableEq J] (σ : BitString n → J)
          (D Y : Type) [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] (s : ℕ)
          (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ),
          (∀ x, IsDensityMatrix (ρ x)) → Fintype.card D ≤ 2^s → Private ρ σ →
          ∀ (m : Pins C → BitString n → Bool) (δ : ℝ), 0 ≤ δ →
            (∀ x, ∀ w ∈ F x, m w x = true →
              Extracts (receiver C e σ ρ F w x true) (receiver C e σ ρ F w x false) δ) →
            (δ*n)^2 ≤ (cap C e univ t - depth C F * t) *
              (δ^2 * (1 + missSquare C e F m) + allowance σ s) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  refine ⟨n,e,hn,hp,he,?_⟩
  intro C t F hC ht hf J _ _ σ D Y _ _ _ _ s ρ hρ hs hr m δ hd h
  exact ((covers_iff hρ).mpr h).parity hd hf hp ht (hC.response_eq he) hρ hs hr


end QGCT.Quantum.SatContrast
