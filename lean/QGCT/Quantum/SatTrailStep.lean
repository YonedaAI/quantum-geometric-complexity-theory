module

public import QGCT.Quantum.SatTrailFirst

/-!
# Restriction to the true answer at the next request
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

variable {a : Bool}

def side (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (w : Pins C) (a : Bool) :=
  A.filter fun x => observe C e w x = a

def rest (F : BitString n → Finset (Pins C)) (w : Pins C) :=
  fun x => (F x).erase w

lemma side_eq (hc : x ∈ side C e A w a) :
    x ∈ A ∧ observe C e w x = a := mem_filter.mp hc

lemma history_step (hx : x ∈ side C e A w a) (hw : w ∈ P) (hr : w.rank < u.rank) :
    history C e (side C e A w a) (P.erase w) u x = history C e A P u x := by
  ext y
  simp only [history,side,mem_filter]
  constructor
  · rintro ⟨⟨hy,he⟩,hg⟩
    refine ⟨hy,fun v hv h => ?_⟩
    by_cases hvw : v = w
    · subst v
      exact (side_eq hx).2.trans he.symm
    exact hg v (mem_erase.mpr ⟨hvw,hv⟩) h
  · rintro ⟨hy,hg⟩
    exact ⟨⟨hy,(hg _ hw hr).symm.trans (side_eq hx).2⟩,
      fun v hv h => hg v (mem_erase.mp hv).2 h⟩

lemma final_step (hx : x ∈ side C e A w a) (hw : w ∈ P) :
    finalCell C e (side C e A w a) (P.erase w) x = finalCell C e A P x := by
  ext y
  simp only [finalCell,side,mem_filter]
  constructor
  · rintro ⟨⟨hy,he⟩,hg⟩
    refine ⟨hy,fun v hv => ?_⟩
    by_cases hvw : v = w
    · subst v
      exact (side_eq hx).2.trans he.symm
    exact hg v (mem_erase.mpr ⟨hvw,hv⟩)
  · rintro ⟨hy,hg⟩
    exact ⟨⟨hy,(hg _ hw).symm.trans (side_eq hx).2⟩,
      fun v hv => hg v (mem_erase.mp hv).2⟩

lemma First.step (hw : First C e t A F w) (hp : Projection e)
    (hf : Schedule C e R t A F) (a : Bool) :
    Schedule C e R t (side C e A w a) (rest F w) := by
  intro x hx u
  have ha := (side_eq hx).1
  by_cases he : u = w
  · subst u
    have hz : localSize C e (side C e A w a) (rest F w x) x w = 0 :=
      least_zero ⟨a,fun _ h => (side_eq (mem_filter.mp h).1).2⟩
    rw [hz]
    simp [rest]
  by_cases hr : w.rank < u.rank
  · rw [localSize,rest,history_step hx (hw.chosen _ ha) hr,mem_erase]
    exact (and_iff_right he).trans (hf x ha u)
  have hn : u ∉ (F x).erase w := fun h => hr (hw.strict ha h)
  have hs : history C e (side C e A w a) (rest F w x) u x ⊆ history C e A (F x) u x := by
    intro y hy
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(side_eq hy).1,fun v hv hvu => hg v
      (mem_erase.mpr ⟨fun he => hr (he ▸ hvu),hv⟩) hvu⟩
  refine iff_of_false hn ?_
  rintro ⟨hu,hg⟩
  exact hn (mem_erase.mpr ⟨he,(hf x ha u).mpr ⟨hu,hg.trans_le (least_mono hp u hs)⟩⟩)


end QGCT.Quantum.SatTrail
