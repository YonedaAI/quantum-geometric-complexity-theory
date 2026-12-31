module

public import QGCT.Quantum.SatBlockFinish

/-!
# Balanced private XOR formulas over reusable values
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

inductive Recipe (S : Set (BooleanFunction n)) : BooleanFunction n → ℕ → Prop
  | read {f : BooleanFunction n} : f ∈ S → Recipe S f 0
  | join {f h : BooleanFunction n} {i j : ℕ} : Recipe S f i → Recipe S h j →
      Recipe S (fun x => f x ^^ h x) (2*(i+j)+4)

lemma Recipe.mono (hf : Recipe S f k) (h : S ⊆ T) : Recipe T f k := by
  induction hf with
  | read hx => exact .read (h hx)
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂

lemma xor_rule (f h : BooleanFunction n) :
    combine true (combine false f h) (fun x => !(combine true f h x)) =
      (fun x => f x ^^ h x) := by
  funext x
  dsimp [combine]
  cases f x <;> cases h x <;> rfl

/-- A private subexpression is built twice when it feeds the two
different tests of the same XOR. -/
theorem Recipe.emit (hf : Recipe S f k) (h : Ready e η S R g p) :
    Ready e η S (f :: R) (g+k) p := by
  induction hf generalizing R g with
  | read hx => exact h.load hx
  | @join f h' i j _ _ ih₁ ih₂ =>
    have hr := Ready.pair false (ih₂ (ih₁ h))
    have hs := (Ready.pair true (ih₂ (ih₁ hr))).neg
    have ht := Ready.pair true hs
    rw [xor_rule] at ht
    exact ht.weaken (by omega) le_rfl

lemma Recipe.split {i j : ℕ} (h : Disjoint A B) (ha : Recipe S (parityOn A) i)
    (hb : Recipe S (parityOn B) j) :
    Recipe S (parityOn (A ∪ B)) (2*(i+j)+4) := by
  rw [show parityOn (A ∪ B) = _ from funext (parityOn_union h)]
  exact .join ha hb


end QGCT.Quantum.SatBlock
