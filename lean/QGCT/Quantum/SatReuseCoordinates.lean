module

public import QGCT.Quantum.SatReuseChain

/-!
# Uniformly independent checks in a single parity chain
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

def source (h : 3*m ≤ k) (i : Fin m) : Fin (k+1) := ⟨i.val,by omega⟩

def pivot (h : 3*m ≤ k) (i : Fin m) : Fin (k+1) := ⟨m + i.val,by omega⟩

def label (h : 3*m ≤ k) (i : Fin m) : Fin (k+1) := ⟨2*m + i.val,by omega⟩

variable (h : 3*m ≤ k)

def tag (x : BitString (k+1)) : BitString m := fun i => x (label h i)

def checks (x : BitString (k+1)) : BitString m :=
  fun i => parityOn (Iic (pivot h i)) x

def coordinate (_h : 3*m ≤ k) (x : BitString (k+1)) (i : Fin (k+1)) :=
  if i.val = k ∨ m ≤ i.val ∧ i.val < 2*m then parityOn (Iic i) x else x i

lemma triangular : Function.Injective (coordinate h) := by
  intro x y he
  by_contra hn
  let A := univ.filter fun i => x i ≠ y i
  have ha : A.Nonempty := by
    by_contra hz
    exact hn (funext fun i => by_contra fun hi => hz ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  let i := A.min' ha
  have hne := (mem_filter.mp (min'_mem A ha)).2
  have ht : parityOn ((Iic i).erase i) x = parityOn ((Iic i).erase i) y := by
    refine parityOn_congr fun j hj => by_contra fun h => ?_
    have hi : i ≤ j := min'_le A j (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (mem_erase.mp hj).1 (le_antisymm (mem_Iic.mp (mem_erase.mp hj).2) hi)
  apply hne
  have hx := congrFun he i
  unfold coordinate at hx
  split at hx
  · rw [parityOn_eq_xor_erase (mem_Iic.mpr le_rfl),
      parityOn_eq_xor_erase (mem_Iic.mpr le_rfl) y,ht] at hx
    exact Bool.xor_left_inj.mp hx
  exact hx

def transform : Equiv.Perm (BitString (k+1)) :=
  Equiv.ofBijective (coordinate h) (Finite.injective_iff_bijective.mp (triangular h))

@[simp] lemma transformed_check (x : BitString (k+1)) (i : Fin m) :
    transform h x (pivot h i) = checks h x i := by
  change coordinate h x (pivot h i) = _
  exact ite_eq_left (.inr ⟨by simp [pivot],by simp [pivot];omega⟩)

@[simp] lemma transformed_tag (x : BitString (k+1)) (i : Fin m) :
    transform h x (label h i) = tag h x i := by
  change coordinate h x (label h i) = _
  exact ite_eq_right (by simp [label];omega)

@[simp] lemma transformed_answer (x : BitString (k+1)) :
    transform h x (Fin.last k) = parity (k+1) x := by
  change coordinate h x _ = _
  rw [coordinate,ite_eq_left (.inl rfl)]
  exact congrArg (parityOn · x) Iic_top


end QGCT.Quantum.SatReuse
