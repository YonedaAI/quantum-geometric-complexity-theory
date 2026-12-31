module

public import QGCT.Quantum.SatCorrelationIndistinguishable

/-!
# Full drift and a small-fiber certificate for both records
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
open Function

/-- Already the common coordinates, before either aggregate bit is
revealed, change at every neighbor of every input. -/
lemma changes (b : Bool) (x : BitString n) (i : Fin n) :
    π.view b x ≠ π.view b (update x i (!(x i))) := by
  intro he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun c => c.2.2.2) he
  obtain ⟨(⟨j,u⟩|l),rfl⟩ := π.surjective i
  · have hj := congrFun h₁ j
    fin_cases u <;> simp [view,localBits,bit,Bool.add_eq_xor,π.injective.eq_iff] at hj
  have hl := congrFun h₂ l
  simp [view,tailBits] at hl

theorem full_drift (b : Bool) : drift (π.view b) = n :=
  alternating _ (π.changes b)

def seed (x : BitString n) : BitString k × BitString k × BitString k :=
  (fun j => π.bit x j 1,fun j => π.bit x j 2,fun j => π.bit x j 4)

lemma seed_injective {x y : BitString n} {b : Bool} (h : π.view b x = π.view b y)
    (hs : π.seed x = π.seed y) : x = y := by
  have h₀ := congrArg Prod.fst h
  have ht := congrArg (fun c => c.2.2.2) h
  obtain ⟨h₁,h'⟩ := Prod.mk.inj hs
  obtain ⟨h₂,h₄⟩ := Prod.mk.inj h'
  funext i
  obtain ⟨(⟨j,u⟩|l),rfl⟩ := π.surjective i
  · have hh := congrFun h₀ j
    have ha : π.bit x j 1 = π.bit y j 1 := congrFun h₁ j
    have hb : π.bit x j 2 = π.bit y j 2 := congrFun h₂ j
    have hc : π.bit x j 4 = π.bit y j 4 := congrFun h₄ j
    simp [view,localBits,ha,hb,hc] at hh
    change π.bit x j u = π.bit y j u
    fin_cases u
    · exact hh.1
    · exact ha
    · exact hb
    · exact hh.2.2
    · exact hc
    exact hh.2.1
  exact congrFun ht l

theorem small_fiber (b : Bool) (x : BitString n) :
    (level (π.view b) univ x).card ≤ 2^(3*k) := by
  have ha {I : Type} {θ : BitString n → I} {u : BitString n} (h : u ∈ level θ univ x) :
      θ u = θ x := (mem_filter.mp h).2
  have h : (level (π.view b) univ x).card ≤
      (univ : Finset (BitString k × BitString k × BitString k)).card :=
    card_le_card_of_injOn π.seed (fun _ _ => mem_univ _) (fun _ hu _ hv =>
      π.seed_injective ((ha hu).trans (ha hv).symm))
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,SatTrace.words] at h
  rwa [show 3*k = k+(k+k) by omega,pow_add,pow_add]

end Layout

end QGCT.Quantum.SatCorrelation
