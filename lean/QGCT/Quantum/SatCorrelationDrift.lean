module

public import QGCT.Quantum.SatCorrelationRetained

/-!
# Full single-bit drift for alternating controls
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
open Function

lemma alternating {I : Type} (θ : BitString n → I)
    (h : ∀ x i, θ x ≠ θ (update x i (!(x i)))) :
    drift θ = n := by
  have he : (univ : Finset (BitString n × Fin n)).card = (boundary θ univ).card := by
    refine card_bij (fun z _ => turn z) ?_ (fun _ _ _ _ h => turn_inj h) ?_
    · rintro ⟨x,i⟩ _
      exact mem_boundary.mpr ⟨mem_univ _,mem_univ _,
        hammingDist_update_of_ne (by simp [turn]),h x i⟩
    rintro ⟨x,y⟩ hy
    obtain ⟨i,hi,ho⟩ := hammingDist_eq_one_iff.mp (mem_boundary.mp hy).2.2.1
    refine ⟨(x,i),mem_univ _,Prod.ext rfl ?_⟩
    change update x i (!(x i)) = y
    funext j
    by_cases hj : j = i
    · subst j
      rw [update_self]
      change x i ≠ y i at hi
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi ⊢
    rw [update_of_ne hj]
    exact ho j hj
  rw [drift,← he,card_univ,Fintype.card_prod,SatTrace.words,Fintype.card_fin]
  push_cast
  field_simp



end QGCT.Quantum.SatCorrelation
