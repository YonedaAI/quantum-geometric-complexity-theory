module

public import QGCT.Quantum.SatReuseFamily

/-!
# Independent virtual flips of any selected shared value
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

variable {L : ℕ} {D : Circuit signature L 1} {e : BitString (k+1) → BitString L}

lemma lift_perm {J : Type} (θ : BitString n → J) (g : Equiv.Perm J)
    (he : ∀ j, (block θ j).card = (block θ (g j)).card) :
    ∃ σ : Equiv.Perm (BitString n), ∀ x, θ (σ x) = g (θ x) := by
  let u (j) : ↥(block θ j) ≃ ↥(block θ (g j)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,he j])
  let τ := fun x => (u (θ x) ⟨x,mem_block.mpr rfl⟩).val
  have hτ (x) : θ (τ x) = g (θ x) := mem_block.mp (u (θ x) ⟨x,mem_block.mpr rfl⟩).property
  have hi : Function.Injective τ := by
    intro x y h
    have heq := g.injective ((hτ x).symm.trans ((congrArg θ h).trans (hτ y)))
    have hh (j) (hj : θ x = j) : τ x = (u j ⟨x,mem_block.mpr hj⟩).val := by
      subst j
      rfl
    rw [hh _ heq] at h
    have hz : u (θ y) ⟨x,mem_block.mpr heq⟩ = u (θ y) ⟨y,mem_block.mpr rfl⟩ :=
      Subtype.ext h
    exact congrArg Subtype.val ((u (θ y)).injective hz)
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hi),hτ⟩

namespace Family

variable (F : Family D e m)

def report (x : BitString (k+1)) := (released D e F.gates x,F.labels x,response D e x)

lemma regular (j : BitString m × BitString m × Bool) :
    (block F.report j).card = 2^(k-2*m) := by
  rcases j with ⟨a,b,c⟩
  refine Eq.trans (congrArg card ?_) (F.law a b c)
  ext x
  simp [report]

def toggle (i : Fin m) : Equiv.Perm (BitString m × BitString m × Bool) :=
  Equiv.prodCongr (shift (oneHot m i)) (Equiv.refl _)

/-- Flip any one selected shared value, while preserving every other
selected value, the public control, and even the answer. -/
theorem intervention (i : Fin m) :
    ∃ σ : Equiv.Perm (BitString (k+1)), ∀ x, F.labels (σ x) = F.labels x ∧
      response D e (σ x) = response D e x ∧
      released D e F.gates (σ x) i = !released D e F.gates x i ∧
      ∀ j, j ≠ i → released D e F.gates (σ x) j = released D e F.gates x j := by
  obtain ⟨σ,hσ⟩ := lift_perm F.report (toggle i)
    (fun j => (F.regular j).trans (F.regular _).symm)
  refine ⟨σ,fun x => ?_⟩
  have he : released D e F.gates (σ x) = released D e F.gates x + oneHot m i :=
    congrArg Prod.fst (hσ x)
  refine ⟨congrArg (fun z => z.2.1) (hσ x),congrArg (fun z => z.2.2) (hσ x),?_,?_⟩
  · simp [he,oneHot,Bool.add_eq_xor]
  exact fun j hj => by simp [he,oneHot,hj,Bool.add_eq_xor]

end Family


end QGCT.Quantum.SatReuse
