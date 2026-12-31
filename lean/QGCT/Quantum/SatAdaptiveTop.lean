module

public import QGCT.Quantum.SatAdaptiveReliable

/-!
# One message for all genuinely shared gates of pinned SAT
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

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

open SatConditional Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ} {decoder : Pins C → BitString n → POVM Bool (D × Y)}
    {lo hi : ℝ}

theorem layout (π : Layout n k r) (hp : Projection e) (hg : response C e = parity n)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s) (hr : Private ρ (π.view false))
    (hc : Adaptive C e (signals C) (π.view false) decoder) :
    (2*(k:ℝ))^2 ≤ reads C e * (price C e ρ decoder (fun _ => 1) (signals C) s + 1) := by
  have hw : Residual (translated (π.view false) (π.mask false) (fun _ => 1))
      (π.view false) (response C e) := by rw [hg]; exact (π.packing false).residual _
  rw [← all_hidden π,retained_eq]
  exact (shared hw hp hρ hs hr hc _).2

theorem layout_reliable (π : Layout n k r) (hp : Projection e) (hg : response C e = parity n)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s) (hr : Private ρ (π.view false))
    (hc : Adaptive C e (signals C) (π.view false) decoder) (hd : Reliable C e ρ decoder (signals C)) :
    (2*(k:ℝ))^2 ≤ (2*C.size+1) * (36 * Real.log 2 * s + 1) := by
  have h := layout π hp hg hρ hs hr hc
  rw [hd.exact] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast reads_bound C e) (by positivity))

variable {Z : Type*} [Fintype Z]

theorem preprocessing (π : Layout n k r) (hp : Projection e)
    (he : ∀ x, Table L (e x) = parity n x)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s) (hr : Private ρ (π.view false))
    (hc : Adaptive C e R (π.view false) decoder)
    (hP : P ⊆ R) (hz : Determines C e R P (π.view false))
    {B : (Record k r × (↥R → Bool)) → BitAlgorithm L Z}
    (hd : Decides e (controls (π.view false) C e R) B T (Table L) (1/3)) :
    (max 0 (2*(k:ℝ) - 36*T))^2 ≤ expected C e R P (π.view false) (fun _ => 1) *
      price C e ρ decoder (fun _ => 1) P s := by
  rw [← all_hidden π,retained_eq]
  refine le_trans ?_ (raw ((π.packing false).residual _) hp hρ hs hr hc hP hz
    (fun _ _ => rfl) (controlled_public B _) (controlled_decides hd he) _)
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub (le_abs_self _) le_rfl)) _

theorem shared_queries (π : Layout n k r) (hp : Projection e)
    (he : ∀ x, Table L (e x) = parity n x)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s) (hr : Private ρ (π.view false))
    (hc : Adaptive C e (signals C) (π.view false) decoder)
    {B : (Record k r × (↥(signals C) → Bool)) → BitAlgorithm L Z}
    (hd : Decides e (controls (π.view false) C e (signals C)) B T (Table L) (1/3)) :
    (max 0 (2*(k:ℝ) - 36*T))^2 ≤ paid C e (signals C) *
      price C e ρ decoder (fun _ => 1) (signals C) s := by
  have hu := expected_le hp (signals C) (signals C) (π.view false) (fun _ => 1)
  rw [signal_cost] at hu
  have hl := preprocessing π hp he hρ hs hr hc Subset.rfl (fun _ h he => (he h).elim) hd
  exact hl.trans (mul_le_mul_of_nonneg_right hu price_nonneg)

/-- One projection works simultaneously for all shared DAGs, mixed
encodings, prior entanglement, adaptive joint readouts and public
coherent probes. The arbitrary Boolean preprocessing need not be correct
on its own in the probe alternative. -/
theorem sat_memory (hl : 78000 ≤ L) :
    ∃ (n k r : ℕ) (π : Layout n k r) (e : BitString n → BitString L),
      0 < k ∧ n = 6*k+r ∧ r < 6 ∧ L ≤ 13000*n ∧ Projection e ∧
      (∀ x, Table L (e x) = parity n x) ∧
      ∀ (C : Circuit signature L 1) (D Y : Type) [Fintype D] [DecidableEq D]
        [Fintype Y] [DecidableEq Y] (s : ℕ)
        (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
        (decoder : Pins C → BitString n → POVM Bool (D × Y)),
        (∀ x, IsDensityMatrix (ρ x)) → Fintype.card D ≤ 2^s → Private ρ (π.view false) →
        Adaptive C e (signals C) (π.view false) decoder →
        (ComputesSAT C → (2*(k:ℝ))^2 ≤ reads C e *
          (price C e ρ decoder (fun _ => 1) (signals C) s + 1)) ∧
        (∀ (Z : Type) [Fintype Z] (B : (Record k r × (↥(signals C) → Bool)) → BitAlgorithm L Z)
            (T : ℕ),
          Decides e (controls (π.view false) C e (signals C)) B T (Table L) (1/3) →
          (max 0 (2*(k:ℝ) - 36*T))^2 ≤ paid C e (signals C) *
            price C e ρ decoder (fun _ => 1) (signals C) s) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection (show 6740 ≤ L by omega)
  obtain ⟨π⟩ := has_layout n
  refine ⟨n,n/6,n%6,π,e,by omega,by omega,by omega,hn,hp,he,?_⟩
  intro C D Y _ _ _ _ s ρ decoder hρ hs hr hc
  exact ⟨fun h => layout π hp (h.response_eq he) hρ hs hr hc,
    fun _ _ _ _ h => shared_queries π hp he hρ hs hr hc h⟩


end QGCT.Quantum.SatAdaptive
