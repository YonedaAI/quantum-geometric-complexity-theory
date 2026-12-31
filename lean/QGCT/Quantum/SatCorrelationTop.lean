module

public import QGCT.Quantum.SatCorrelationProfile

/-!
# Separating two kinds of public control on the very same SAT tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {r : ℕ}

namespace Layout

variable (π : Layout n k r)
/-- Every SAT DAG has to pay for its failures to separate translated
pairs at the actual reused gates. The projection and layout are fixed
before the circuit is chosen. -/
theorem pressure (hp : Projection e) (he : ∀ x, Table L (e x) = parity n x)
    (hc : ComputesSAT C) :
    paid C e (signals C) +
      retained (record C e (signals C)) (π.mask false) (fun _ => 1)^2 ≤ (SatFlow.reads C e:ℝ) :=
  (π.packing false).output hp (hc.response_eq he)

/-- The shared transcript may have arbitrary length, arbitrary nonlinear
postprocessing, and joint entropy linear in the input length. If it is
determined by the first record, the circuit has quadratic size. -/
theorem shared_symmetry (hp : Projection e) (he : ∀ x, Table L (e x) = parity n x)
    (hc : ComputesSAT C)
    (hs : ∀ x y, π.view false x = π.view false y →
      record C e (signals C) x = record C e (signals C) y) :
    paid C e (signals C) + (2*k)^2 ≤ 2*C.size+1 := by
  have hv (z) : Period (record C e (signals C)) (π.mask false z) :=
    fun x => hs _ _ (π.hidden z x)
  have hu := π.pressure hp he hc
  rw [retained_full hv,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Nat.mul_comm k,nsmul_eq_mul,mul_one] at hu
  exact (show _ ≤ SatFlow.reads C e by exact_mod_cast hu).trans (reads_bound _ _)

end Layout

/-- Every sufficiently large SAT slice has a fixed parity projection and
two controls on that projection giving a sharp stress test for reuse.
Their entire laws still agree after conditioning on fewer than 2k bits.
All coherent processes with fewer than k input queries have the same
mean acceptance in both worlds, even if the control chooses the process.
One control determines SAT exactly, while the other needs at least k
such queries for bounded error. -/
theorem sat_comparison (hl : 78000 ≤ L) :
    ∃ (n k r : ℕ) (π : Layout n k r) (e : BitString n → BitString L),
      0 < k ∧ n = 6*k+r ∧ r < 6 ∧ L ≤ 13000*n ∧ Projection e ∧
      (∀ x, Table L (e x) = parity n x) ∧
      (∀ x, Layout.recover (π.view true x) = Table L (e x)) ∧
      (∀ b, drift (π.view b) = n ∧ (n:ℝ) - 3*k ≤ entropy (π.view b)) ∧
      entropy (π.view true) = entropy (π.view false) ∧
      (∀ (S : Finset (Fin n)), S.card < 2*k → ∀ c,
        (cell (π.view true) S c).card = (cell (π.view false) S c).card) ∧
      (∀ (Z : Type) [Fintype Z] (B : Record k r → BitAlgorithm L Z) (T : ℕ), T < k →
        (∑ x, (B (π.view true x)).accept T (e x)) =
          ∑ x, (B (π.view false x)).accept T (e x)) ∧
      (∀ (Z : Type) [Fintype Z] (B : Record k r → BitAlgorithm L Z) (T : ℕ),
        Decides e (π.view false) B T (Table L) (1/3) → k ≤ T) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection (show 6740 ≤ L by omega)
  obtain ⟨π⟩ := has_layout n
  have hk : 0 < n/6 := by omega
  exact ⟨n,n/6,n%6,π,e,hk,by omega,by omega,hn,hp,he,
    fun x => (π.reveal x).trans (he x).symm,
    fun b => ⟨π.full_drift b,π.entropy_large b⟩,π.entropy_eq hk,
    fun _ h => π.conditional_laws h,fun _ _ B _ h => π.coherent_laws hp B h,
    fun _ _ _ _ h => π.hard_bits hp he h⟩

end QGCT.Quantum.SatCorrelation
