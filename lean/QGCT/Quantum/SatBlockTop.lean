module

public import QGCT.Quantum.SatBlockLower

/-!
# The shared cost profile on the pinned SAT parity promise
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {r c N H : ℕ} {a : Fin n → Fin L}

/-- A two-sided estimate for each cost functional separately. In
particular, the upper witnesses for different clip levels may differ. -/
def Profile (e : BitString n → BitString L) (r : ℕ) :=
  (∃ C : Circuit signature L 1, Within C e r ∧
    r * SatBand.totalCost C e ∅ ^ 2 ≤ 512*n^3) ∧
  (∀ N : ℕ, r ≤ N → ∃ C : Circuit signature L 1, Within C e r ∧
    r * SatBand.clippedCost C e N ∅ ^ 3 ≤ 8192*n^3*N) ∧
  (∀ C : Circuit signature L 1, Within C e r → ∀ E : Finset (Pins C),
    (196*r*(E.card+1) ≤ n → n^3 ≤ 784*r*(E.card+1) * SatBand.totalCost C e E ^ 2) ∧
    (∀ N : ℕ, 49*r ≤ N → 1024*r*(E.card+1)^3*N^2 ≤ n^3 →
      n^3*N ≤ 1024*r * SatBand.clippedCost C e N E ^ 3))

theorem profile (hp : Projection e) {v : BooleanFunction L}
    (he : ∀ x, v (e x) = parity n x) (hr : 0 < r) (hn : r ≤ n) :
    Profile e r := by
  obtain ⟨a,ha⟩ := SatReuse.selectors hp he
  obtain ⟨C,hC,hg,hp'⟩ := total ha hr hn
  refine ⟨⟨C,⟨hC,hg⟩,hp'⟩,?_,?_⟩
  · intro N hN
    obtain ⟨D,hD,hs,ht⟩ := cost ha hr hn hN
    exact ⟨D,⟨hD,hs⟩,ht⟩
  intro D hD E
  exact ⟨hD.total hp hr hn,fun _ hN => hD.cost hp hr hn hN⟩

/-- The upper witnesses are circuits on all L bits, guaranteed to
agree with SAT only on this restriction. The lower bounds therefore
also apply to any circuit agreeing with SAT everywhere. -/
theorem sat_profile (hl : 6740 ≤ L) :
    ∃ (n : ℕ) (e : BitString n → BitString L),
      L ≤ 13000*n ∧ Projection e ∧ (∀ x, Table L (e x) = parity n x) ∧
      ∀ r : ℕ, 0 < r → r ≤ n → Profile e r := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  exact ⟨n,e,hn,hp,he,fun _ hr h => profile hp he hr h⟩


end QGCT.Quantum.SatBlock
