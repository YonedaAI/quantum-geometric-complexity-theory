module

public import QGCT.Quantum.SatTrailExpense

/-!
# A signed rectangle charge at adaptive stopping cells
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

def Separates (C : Circuit signature L 1) (e : BitString n → BitString L)
    (W : BitString n → BitString n → ℝ) :=
  ∀ x y, W x y ≠ 0 → response C e x ≠ response C e y

lemma mass_step (hw : Witness W p) (C : Circuit signature L 1)
    (e : BitString n → BitString L) (A : Finset (BitString n)) (w : Pins C) :
    rectangle W A A =
      rectangle W (side C e A w true) (side C e A w true) +
      rectangle W (side C e A w false) (side C e A w false) +
      2 * rectangle W (side C e A w true) (side C e A w false) := by
  obtain ⟨he,hd⟩ := sides C e A w
  have h := rectangle_join W hd
  rw [he,rectangle_swap hw.symmetric (side C e A w false) (side C e A w true)] at h
  linarith only [h]

lemma base (hw : Witness W p) (hp : Projection e) (ho : Separates C e W)
    (A : Finset (BitString n)) :
    rectangle W A A ^ 2 ≤ least C e (C.outputs 0) A * energy p A * energy p A := by
  let w := C.outputs 0
  let B := side C e A w true
  let U := side C e A w false
  have hz (a) : rectangle W (side C e A w a) (side C e A w a) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
      by_contra fun h => ho _ _ h ((side_eq hx).2.trans (side_eq hy).2.symm)
  have hc : Certified W p B U (least C e w A) := split_gate hw hp w
  obtain ⟨he,hd⟩ := sides C e A w
  have hs : energy p A = energy p B + energy p U := (congrArg (energy p) he).symm.trans
    (energy_join p hd)
  rw [mass_step hw C e A w,hz,hz,zero_add,zero_add,hs]
  change (2 * rectangle W B U)^2 ≤
    least C e w A * (energy p B + energy p U) * (energy p B + energy p U)
  unfold Certified at hc
  linarith only [hc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (least C e w A))
    (sq_nonneg (energy p B - energy p U))]

lemma First.reduces (hh : First C e t A F w) (hn : A.Nonempty) (a : Bool) :
    ((side C e A w a).biUnion (rest F w)).card < (A.biUnion F).card := by
  apply card_lt_card
  constructor
  · intro v hv
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨x,(side_eq hx).1,(mem_erase.mp hy).2⟩
  · obtain ⟨x,hx⟩ := hn
    intro hs
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp (hs (mem_biUnion.mpr ⟨x,hx,hh.chosen x hx⟩))
    exact notMem_erase w (F y) hy


end QGCT.Quantum.SatTrail
