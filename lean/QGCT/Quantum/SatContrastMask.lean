module

public import QGCT.Quantum.SatContrastCapacity

/-!
# Retaining an arbitrary subset of actual requests
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatContrast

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

open SatTrail

variable {m : Pins C → BitString n → Bool}

def omitted (C : Circuit signature L 1) (F : BitString n → Finset (Pins C))
    (m : Pins C → BitString n → Bool) (f : Pins C → BitString n → ℝ) :=
  mean C F (fun w x => if m w x then 0 else f w x)

def missCount (C : Circuit signature L 1) (F : BitString n → Finset (Pins C))
    (m : Pins C → BitString n → Bool) :=
  omitted C F m (fun _ _ => 1)

def missScore (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (m : Pins C → BitString n → Bool) :=
  omitted C F m (score C e F)

def missSquare (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (m : Pins C → BitString n → Bool) :=
  omitted C F m (fun w x => score C e F w x ^ 2)

lemma missSquare_le : missSquare C e F m ≤ missScore C e F m := by
  refine mean_mono fun x w _ => ?_
  split
  · exact le_rfl
  exact pow_le_of_le_one score_nonneg score_le (by norm_num)

lemma missScore_le : missScore C e F m ≤ missCount C F m := by
  refine mean_mono fun x w _ => ?_
  split
  · exact le_rfl
  exact score_le

def retain (m : Pins C → BitString n → Bool) (w : Pins C) (x : BitString n) : ℝ :=
  if m w x then 1 else 0

lemma retain_count (C : Circuit signature L 1) (F : BitString n → Finset (Pins C))
    (m : Pins C → BitString n → Bool) :
    depth C F - missCount C F m = mean C F (fun w x => retain m w x ^ 2) := by
  rw [sub_eq_iff_eq_add,depth,length_eq,missCount,omitted,mean_add]
  change mean C F _ = _
  congr 1
  funext w x
  cases h : m w x <;> simp [retain,h]

lemma retain_score (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (m : Pins C → BitString n → Bool) :
    uncertaintySum C e F - missScore C e F m =
      mean C F (fun w x => retain m w x * score C e F w x) := by
  rw [sub_eq_iff_eq_add,score_eq,missScore,omitted,mean_add]
  congr 1
  funext w x
  cases h : m w x <;> simp [retain,h]

lemma retain_nonneg (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) (m : Pins C → BitString n → Bool) :
    0 ≤ uncertaintySum C e F - missScore C e F m := by
  rw [retain_score]
  exact mean_nonneg fun _ _ => mul_nonneg (by unfold retain; split <;> norm_num) score_nonneg


end QGCT.Quantum.SatContrast
