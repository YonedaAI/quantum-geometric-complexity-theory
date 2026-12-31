module

public import QGCT.Quantum.SatTrailInduction

/-!
# Weighted number of expensive requests on the actual path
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

def levy (C : Circuit signature L 1) (p : BitString n → ℝ)
    (f : Pins C → BitString n → ℝ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :=
  ∑ x ∈ A, p x ^ 2 * ∑ w ∈ F x, f w x

lemma levy_nonneg {f : Pins C → BitString n → ℝ} (hf : ∀ w x, 0 ≤ f w x) :
    0 ≤ levy C p f A F :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => hf _ _)

lemma First.levy_step (hw : First C e t A F w) (p : BitString n → ℝ)
    (f : Pins C → BitString n → ℝ) :
    levy C p f A F = levy C p f (side C e A w true) (rest F w) +
      levy C p f (side C e A w false) (rest F w) + ∑ x ∈ A, p x ^ 2 * f w x := by
  obtain ⟨he,hd⟩ := sides C e A w
  unfold levy
  rw [← sum_union hd,he,← sum_add_distrib]
  exact sum_congr rfl fun x hx => by rw [rest,← mul_add,sum_erase_add _ _ (hw.chosen _ hx)]

def lengthSum (C : Circuit signature L 1) (p : BitString n → ℝ)
    (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :=
  ∑ x ∈ A, p x ^ 2 * (F x).card

lemma length_nonneg : 0 ≤ lengthSum C p A F :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma length_eq (C : Circuit signature L 1) (p : BitString n → ℝ)
    (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :
    lengthSum C p A F = levy C p (fun _ _ => 1) A F := by
  simp [levy,lengthSum]

theorem count_reserve (C : Circuit signature L 1) (e : BitString n → BitString L)
    (t : ℕ) (p : BitString n → ℝ) :
    Reserve C e t p (fun _ _ => True) (fun A F => energy p A + lengthSum C p A F) where
  floor _ := le_add_of_nonneg_right length_nonneg
  next := by
    intro A F w _ hw
    refine ⟨fun _ => trivial,?_⟩
    obtain ⟨he,hd⟩ := sides C e A w
    have ht : energy p A = energy p (side C e A w true) + energy p (side C e A w false) :=
      (congrArg (energy p) he).symm.trans (energy_join p hd)
    dsimp
    rw [length_eq,length_eq,length_eq,hw.levy_step]
    simp only [mul_one,show (∑ x ∈ A, p x ^ 2) = energy p A from rfl]
    constructor
    · linarith only [ht,energy_nonneg p A]
    rw [ht]
    linarith only [sq_nonneg (energy p (side C e A w true) - energy p (side C e A w false))]

theorem Schedule.count (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    (hw : Witness W p) (ho : Separates C e W) :
    rectangle W A A ^ 2 ≤ expense C e p A F * (energy p A + lengthSum C p A F) :=
  hf.charge hp ht hw ho (count_reserve _ _ _ _) trivial


end QGCT.Quantum.SatTrail
