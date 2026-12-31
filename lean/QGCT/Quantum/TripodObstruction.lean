module

public import QGCT.Quantum.TripodFan

/-!
# An obstruction is determined by one incoming wire

A second reader that coincides with a private successor cannot have an open neighborhood. It is either an extra covered gate or a wire already credited for having just one possible mark. The two consecutive gate and raw-input pairs uniquely determine the terminal.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}

variable (ht : 2*(k+1)^t+2 < m)

def Points (C : Circuit signature (m*m) 1) (y : Fin C.size) (w : Wire (m*m) C.size) :=
  ∃ g r i j, w = .gate g ∧ Reads C i g ∧ Feeds C r g ∧ Reads C j r ∧ Feeds C y r

lemma points_unique (h : Points C y w) (e : Points C z w) : y = z := by
  obtain ⟨g,r,i,j,rfl,hi,hg,hj,hr⟩ := h
  obtain ⟨a,b,_,_,eq,_,ea,_,eb⟩ := e
  obtain rfl := Wire.gate.inj eq
  obtain rfl := one_parent hi hg ea
  exact one_parent hj hr eb

def obstacles (A : Finset (Gain C (arcInputs m))) :=
  stubs A ∪ (extra A).image (Wire.gate (inputCount:=m*m))

lemma obstacle_count {Y : Finset (Fin C.size)}
    (h : ∀ y ∈ Y, ∃ w ∈ obstacles A, Points C y w) :
    Y.card ≤ (stubs A).card+(extra A).card := by
  by_cases e : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp e]
  let : Nonempty (Wire (m*m) C.size) := ⟨.gate e.choose⟩
  choose! v hv he using h
  have hu : Y.card ≤ (obstacles A).card := by
    apply card_le_card_of_injOn v hv
    intro y hy z hz eq
    exact points_unique (he _ hy) (eq.symm ▸ he z hz)
  exact hu.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

namespace Fan

variable (D : Fan A k t y) {v v' : ↥(users C y)}

def Clear := ∀ v v', D.mate v ≠ D.succ v'

lemma mate_arm (h : Safe A 1 (.gate (D.mate v))) : Arm A (D.label v) (D.mate v) :=
  ⟨(D.arm v).toFrame,(D.arm v).mem,(D.arm v).free,D.reads v,
    ⟨v.val,(D.ne v).symm,D.raw v⟩,fun {_} => (D.arm v).open1,h⟩

lemma failed (hn : ¬ D.Clear) : ∃ w ∈ obstacles A, Points C y w := by
  unfold Clear at hn
  push Not at hn
  obtain ⟨v,v',eq⟩ := hn
  have h : Feeds C v'.val (D.mate v) := eq.symm ▸ D.sends v'
  have nv : v.val ∉ rows A k t y := by
    intro hv
    exact (D.inner_mate hv).early.not_ge ((D.later v').le.trans_eq eq.symm)
  have ne : v ≠ v' := by
    intro e
    subst v'
    exact (D.arm v).no_direct (D.raw v) h (D.reads v)
  have si := (D.internal (D.one_out ne nv)).1
  refine ⟨.gate (D.mate v),?_,D.mate v,v'.val,D.label v,D.label v',
    rfl,D.reads v,h,D.raw v',receives v'⟩
  by_cases he : D.mate v ∈ covered A
  · exact mem_union_right _ (mem_image_of_mem _
      (mem_sdiff.mpr ⟨he,(D.mate_open v).outside⟩))
  have hp : Wire.gate (D.mate v) ∈ incoming A := by
    by_contra e
    have hs : Safe A 1 (.gate (D.mate v)) := away (mt gate_inside.mp he) (by
      intro j hj
      rw [show j = 0 by omega]
      exact e)
    exact (D.mate_arm hs).no_private h (eq.symm ▸ D.private_user v') (D.user_open v')
  exact mem_union_left _ (mem_filter.mpr ⟨hp,D.label v',D.label v,D.mate v,v'.val,
    rfl,D.reads v,si,D.raw v',h,y,receives v'⟩)

end Fan

end QGCT.Quantum.Tripod
