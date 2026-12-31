module

public import QGCT.Quantum.SatTrailRequest

/-!
# One information budget for every adaptive stopping cell
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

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

open SatAdaptive Cslib.Quantum

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ : BitString n → Matrix H H ℂ} {decoder : Pins C → BitString n → POVM Bool H}

lemma First.delta (hw : First C e t A F w) (ρ : BitString n → Matrix H H ℂ)
    (decoder : Pins C → BitString n → POVM Bool H) (p : BitString n → ℝ) :
    let B := side C e A w true
    let U := side C e A w false
    let J := supply C e ρ decoder p
    let Q := potential C e ρ decoder (1/3) (2/3) p
    J A F - (J B (rest F w) + J U (rest F w)) =
      9 * (Q {w} A - (Q ∅ B + Q ∅ U)) := by
  intro B U J Q
  obtain ⟨he,hd⟩ := sides C e A w
  have ht : energy p A = energy p B + energy p U :=
    (congrArg (energy p) he).symm.trans (energy_join p hd)
  have hu : missed C e ρ decoder p A F = missed C e ρ decoder p B (rest F w) +
      missed C e ρ decoder p U (rest F w) + debt C e ρ decoder (1/3) (2/3) p w A :=
    hw.levy_step p _
  unfold J Q supply potential
  rw [hu,ht]
  simp only [SatAdaptive.total,sum_empty,sum_singleton]
  ring

theorem quantum_reserve (C : Circuit signature L 1) (e : BitString n → BitString L)
    (t : ℕ) (p : BitString n → ℝ) (hρ : ∀ x, IsDensityMatrix (ρ x))
    (decoder : Pins C → BitString n → POVM Bool H) :
    Reserve C e t p (Responsive C e decoder) (supply C e ρ decoder p) where
  floor _ := supply_floor hρ
  next := by
    intro A F w hc hw
    refine ⟨hw.responds hc,?_⟩
    obtain ⟨he,hd⟩ := sides C e A w
    have hh := SatAdaptive.split hρ (lo:=1/3) (hi:=2/3) (by norm_num) p
      (mem_singleton_self w) hd (by rw [he]; exact hw.fixed hc)
      (fun _ hx => (side_eq hx).2) (fun _ hx => (side_eq hx).2)
    dsimp only at hh ⊢
    rw [he,erase_singleton] at hh
    rw [hw.delta ρ decoder p]
    exact ⟨mul_nonneg (by norm_num) hh.1,by linarith only [hh.2]⟩

theorem Schedule.recovery (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    (hw : Witness W p) (ho : Separates C e W)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hc : Responsive C e decoder A F) :
    rectangle W A A ^ 2 ≤ expense C e p A F * supply C e ρ decoder p A F :=
  hf.charge hp ht hw ho (quantum_reserve _ _ _ _ hρ _) hc

theorem Schedule.parity_recovery (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hg : response C e = parity n)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hc : Responsive C e decoder univ F) :
    (n:ℝ)^2 ≤ average C e F * (supply C e ρ decoder (ones n) univ F / energy (ones n) univ) := by
  obtain ⟨W,hw,ho,hm⟩ := parity_witness hg
  have hx := hf.recovery hp ht hw ho hρ hc
  have he := unit_pos n
  have hu := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) he.le) hm 2).trans hx
  rw [mul_pow] at hu
  rw [average,div_mul_div_comm,← sq,le_div_iff₀ (by positivity)]
  exact hu


end QGCT.Quantum.SatTrail
