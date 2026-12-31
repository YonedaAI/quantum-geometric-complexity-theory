module

public import QGCT.Quantum.PanelThreshold
public import QGCT.Quantum.ArcSymmetry

/-!
# A permutation-invariant monotone test graph predicate

Six high-outdegree vertices have pairwise incomparable in- and
outdegree thresholds. A reciprocal neighbor of such a vertex can
identify a requested endpoint. All conditions are increasing in the
off-diagonal bits, and no diagonal bit is read by the predicate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

open QGCT.Quantum.Switch

variable {m : ℕ} {x y z : BitString (m*m)} {u v w : Fin m}

def arc (b : Bool) (v u : Fin m) := if b then edge u v else edge v u

def neighbors (b : Bool) (v : Fin m) (x : BitString (m*m)) :=
  (univ.erase v).filter fun u => x (arc b v u) = true

@[simp] lemma mem_neighbors {b : Bool} :
    u ∈ neighbors b v x ↔ u ≠ v ∧ x (arc b v u) = true := by
  simp [neighbors]

def threshold (m : ℕ) (b : Bool) : Option (Fin 6) → ℕ
  | none => 1
  | some r => if b then 6-r.val else m-11+r.val

def reaches (b : Bool) (r : Option (Fin 6)) (v : Fin m) : BooleanFunction (m*m) :=
  fun x => decide (threshold m b r ≤ (neighbors b v x).card)

def hub (r : Fin 6) (v : Fin m) : BooleanFunction (m*m) :=
  fun x => reaches false (some r) v x && reaches true (some r) v x

def reciprocal (v u : Fin m) : BooleanFunction (m*m) :=
  fun x => x (edge v u) && x (edge u v)

def label (r : Fin 6) (v : Fin m) : BooleanFunction (m*m) :=
  fun x => decide (∃ u ∈ univ.erase v, (hub r u x && reciprocal v u x) = true)

def readArc (p q : Fin 6) : BooleanFunction (m*m) :=
  fun x => decide (∃ v ∈ univ, (label p v x &&
    decide (∃ u ∈ univ.erase v, (label q u x && x (edge v u)) = true)) = true)

def positive (m : ℕ) : BooleanFunction (m*m) :=
  fun x => decide (∀ v ∈ univ, (reaches false none v x && reaches true none v x) = true)

def test (m : ℕ) : BooleanFunction (m*m) :=
  fun x => positive m x && ((readArc 0 1 x && readArc 4 5 x) || readArc 2 3 x)

@[simp] lemma hub_iff {r : Fin 6} :
    hub r v x = true ↔ m-11+r.val ≤ (neighbors false v x).card ∧
      6-r.val ≤ (neighbors true v x).card := by simp [hub,reaches,threshold]

@[simp] lemma label_iff {r : Fin 6} :
    label r v x = true ↔ ∃ u, u ≠ v ∧ hub r u x = true ∧
      x (edge v u) = true ∧ x (edge u v) = true := by simp [label,reciprocal,and_assoc]

@[simp] lemma read_iff {p q : Fin 6} :
    readArc p q x = true ↔ ∃ v, label p v x = true ∧
      ∃ u, u ≠ v ∧ label q u x = true ∧ x (edge v u) = true := by
  simp only [readArc,decide_eq_true_eq,mem_univ,true_and,Bool.and_eq_true,mem_erase,and_true]

@[simp] lemma positive_iff :
    positive m x = true ↔ ∀ v, (∃ u, u ≠ v ∧ x (edge v u) = true) ∧
      ∃ u, u ≠ v ∧ x (edge u v) = true := by
  simp only [positive,decide_eq_true_eq,mem_univ,forall_true_left,Bool.and_eq_true,
    reaches,threshold,Nat.one_le_iff_ne_zero,← Nat.pos_iff_ne_zero,card_pos,
    Finset.Nonempty,mem_neighbors,arc,Bool.false_eq_true,↓reduceIte]

end QGCT.Quantum.Panel
