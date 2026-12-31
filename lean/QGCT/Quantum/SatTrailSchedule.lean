module

public import QGCT.Quantum.SatAdviceTop

/-!
# Threshold selection by exact formula cost on the current history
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

/-- The public cell refined by true values of the earlier requests. -/
def history (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (P : Finset (Pins C)) (w : Pins C) (x : BitString n) :=
  A.filter fun y => ∀ u ∈ P, u.rank < w.rank → observe C e u x = observe C e u y

def finalCell (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (P : Finset (Pins C)) (x : BitString n) :=
  A.filter fun y => ∀ u ∈ P, observe C e u x = observe C e u y

def localSize (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (P : Finset (Pins C)) (x : BitString n) (w : Pins C) :=
  least C e w (history C e A P w x)

def outputSize (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (P : Finset (Pins C)) (x : BitString n) :=
  least C e (C.outputs 0) (finalCell C e A P x)

/-- At each candidate gate request its true value precisely if its
minimum formula cost, after all previous replies, exceeds t. -/
def Schedule (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (t : ℕ) (A : Finset (BitString n))
    (F : BitString n → Finset (Pins C)) :=
  ∀ x ∈ A, ∀ w, w ∈ F x ↔ w ∈ R ∧ t < localSize C e A (F x) x w

lemma history_insert (h : w.rank ≤ u.rank) :
    history C e A (insert u P) w x = history C e A P w x := by
  ext y
  simp [history,h.not_gt]

lemma pointwise (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (t : ℕ) (A : Finset (BitString n)) (x : BitString n) :
    ∃ P, ∀ w, w ∈ P ↔ w ∈ R ∧ t < localSize C e A P x w := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with he|hn
    · exact ⟨∅,by simp [he]⟩
    obtain ⟨w,hw,hm⟩ := exists_max_image R Wire.rank hn
    obtain ⟨P,hP⟩ := ih (R.erase w) (erase_ssubset hw)
    by_cases h : t < localSize C e A P x w
    · refine ⟨insert w P,?_⟩
      intro v
      by_cases hv : v ∈ R
      · have he : localSize C e A (insert w P) x v = localSize C e A P x v := by
          rw [localSize,history_insert (hm _ hv),localSize]
        by_cases heq : v = w
        · subst v
          simp [he,h,hw]
        simp [he,hP,hv,heq]
      have hne : v ≠ w := by rintro rfl; contradiction
      simp [hv,hne,hP]
    refine ⟨P,fun v => ?_⟩
    by_cases heq : v = w
    · subst v
      simp [hP,h]
    simp [hP,heq]

theorem schedule_exists (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (t : ℕ) (A : Finset (BitString n)) :
    ∃ F, Schedule C e R t A F := by
  choose F hF using pointwise C e R t A
  exact ⟨F,fun x _ => hF x⟩


end QGCT.Quantum.SatTrail
