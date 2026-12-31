module

public import QGCT.Quantum.SatBandQuantum

/-!
# A polynomial lower bound on the summed shared costs of the pinned SAT table
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBand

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

open SatConditional SatTrail SatContrast

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

variable {d Z N : ℝ}

def clippedCost (C : Circuit signature L 1) (e : BitString n → BitString L)
    (N : ℕ) (P : Finset (Pins C)) :=
  ∑ w ∈ signals C \ P, min N (least C e w univ)

lemma volume_nat (C : Circuit signature L 1) (e : BitString n → BitString L)
    (N : ℕ) (P : Finset (Pins C)) :
    volume C e N P = (clippedCost C e N P:ℝ) := by
  simp only [volume,clippedCost,Nat.cast_sum,Nat.cast_min]

theorem cubic_nat {N m : ℕ} (hp : Projection e) (hd : (m:ℝ) ≤ drift (response C e))
    (hc : 2*C.size+1 ≤ m*N) (P : Finset (Pins C)) :
    27*m^4*N ≤ 64*(2*C.size+1)*((P.card+1)*N + clippedCost C e N P)^3 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hc
  have hh := cubic (N:=(N:ℝ)) hp hd (Nat.cast_pos.mpr hm) (by exact_mod_cast hc) P
  rw [volume_nat] at hh
  exact_mod_cast hh

theorem fourth_nat {m : ℕ} (hp : Projection e) (hd : (m:ℝ) ≤ drift (response C e))
    (he : 4*(2*C.size+1)*(P.card+1) ≤ m^2) :
    m^4 ≤ 16*(2*C.size+1)*(P.card+1)*totalCost C e P ^ 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at he
  exact_mod_cast fourth (P:=P) hp hd (Nat.cast_pos.mpr hm) (by exact_mod_cast he)

/-- The same projection works for all DAGs, clipping levels and
erased sets. All remaining shared gates count at most once. -/
theorem sat_band (hl : 6740 ≤ L) :
    ∃ (n : ℕ) (e : BitString n → BitString L),
      L ≤ 13000*n ∧ Projection e ∧ (∀ x, Table L (e x) = parity n x) ∧
      ∀ (C : Circuit signature L 1), ComputesSAT C → ∀ (P : Finset (Pins C)),
        (∀ N : ℕ, 2*C.size+1 ≤ n*N →
          27*n^4*N ≤ 64*(2*C.size+1)*((P.card+1)*N + clippedCost C e N P)^3) ∧
        (4*(2*C.size+1)*(P.card+1) ≤ n^2 →
          n^4 ≤ 16*(2*C.size+1)*(P.card+1)*totalCost C e P ^ 2) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  refine ⟨n,e,hn,hp,he,?_⟩
  intro C hC P
  have hd : (n:ℝ) ≤ drift (response C e) := by rw [hC.response_eq he]; exact parity_sensitivity _
  exact ⟨fun _ hc => cubic_nat hp hd hc P,fourth_nat hp hd⟩


end QGCT.Quantum.SatBand
