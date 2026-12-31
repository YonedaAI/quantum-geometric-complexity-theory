module

public import QGCT.Quantum.SatReuseChain
public import CslibFrontier.Computability.Circuit.Boolean.Substitution

/-!
# Optimal binary size on projections of the public input
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable {L : ℕ} {e : BitString n → BitString L}

/-- If a projection realizes parity it must expose each raw bit. -/
theorem selectors (hp : Projection e) {g : BooleanFunction L}
    (he : ∀ x, g (e x) = parity n x) :
    ∃ a : Fin n → Fin L, ∀ x, e x ∘ a = x := by
  have ht (i : Fin n) : ∃ j, ∀ x, e x j = x i := by
    by_contra hn
    let x : BitString n := fun _ => false
    let y := Function.update x i (!x i)
    have hxy : e y = e x := by
      funext j
      rcases hp j with ⟨c,hc⟩|⟨r,hr⟩
      · rw [hc,hc]
      have hi : r ≠ i := fun h => hn ⟨j,h ▸ hr⟩
      rw [hr,hr]
      exact Function.update_of_ne hi _ _
    have h := he y
    rw [hxy,he,parity_update_not] at h
    simp at h
  choose a ha using ht
  exact ⟨a,fun x => funext fun i => ha i x⟩

theorem substitute_eq (hp : Projection e) :
    ∃ ρ : Fin L → Fin n ⊕ Bool, substitute ρ = e := by
  have ht (j : Fin L) : ∃ r : Fin n ⊕ Bool, ∀ x, r.elim x id = e x j := by
    rcases hp j with ⟨c,hc⟩|⟨i,hi⟩
    · exact ⟨.inr c,fun x => (hc x).symm⟩
    exact ⟨.inl i,fun x => (hi x).symm⟩
  choose ρ hρ using ht
  exact ⟨ρ,funext fun x => funext fun j => hρ j x⟩

/-- Optimality holds among all public-input DAGs merely correct on
the projected slice. No assumption on their behavior elsewhere. -/
theorem projection_lower (hp : Projection e) {D : Circuit signature L 1}
    (hd : response D e = parity n) : 3*(n-1) ≤ D.program.cost binaryCost := by
  obtain ⟨ρ,rfl⟩ := substitute_eq hp
  have hc : (D.comp (substituteCircuit ρ)).Computes interpretation (single (parity n)) := by
    intro x
    funext i
    rw [Circuit.eval_comp,eval_substituteCircuit,Subsingleton.elim i 0]
    exact congrFun hd x
  have hl := three_mul_le_cost_of_computes_parity hc
  simpa only [Circuit.cost_program_comp,cost_program_substituteCircuit,
    binaryCost_const,zero_add,add_zero] using hl


end QGCT.Quantum.SatReuse
