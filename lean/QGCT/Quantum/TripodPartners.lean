module

public import QGCT.Quantum.TripodObstruction

/-!
# Replacing a repeated reader by the primary merge

A repeated second reader occurs only when the unique outside user shares its second reading with an inside user. Assign the primary merge to the outside user in this case. This produces as many distinct gate positions as there are user labels.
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

namespace Fan

variable (D : Fan A k t y) {v v' v'' : ↥(users C y)}

def Repeated (v : ↥(users C y)) :=
  v.val ∉ rows A k t y ∧ ∃ u, v ≠ u ∧ D.mate v = D.mate u

def alt (v : ↥(users C y)) :=
  if D.Repeated v then D.shape.merge else D.mate v

lemma alt_cases (v) : D.alt v = D.shape.merge ∨ D.alt v = D.mate v := by
  unfold alt
  split <;> simp

lemma mate_ne_merge (v) : D.mate v ≠ D.shape.merge := by
  intro h
  have e := D.reads v
  rw [h,Reads,D.shape.pair.args_eq,mem_insert,mem_singleton] at e
  rcases e with e|e <;> contradiction

lemma mate_ne (v) : D.mate v ≠ y := by
  intro h
  have e := D.reads v
  rw [h,Reads,D.shape.top.args_eq,mem_insert,mem_singleton] at e
  rcases e with e|e <;> contradiction

lemma alt_ne (v) : D.alt v ≠ y := by
  rcases D.alt_cases v with h|h
  · exact h.trans_ne (before D.shape.feeds).ne
  exact h.trans_ne (D.mate_ne v)

lemma alt_user (v) : D.alt v ∉ users C y := by
  rcases D.alt_cases v with h|h
  · rw [h]
    exact fun e => (before D.shape.feeds).not_ge (before (mem_users.mp e)).le
  rw [h]
  exact D.not_user v

lemma alt_succ (h : D.Clear) (v v') : D.alt v ≠ D.succ v' := by
  rcases D.alt_cases v with e|e
  · exact e.trans_ne ((before D.shape.feeds).trans (D.later v')).ne
  exact e.trans_ne (h v v')

lemma alt_open (v) : OpenGate A (D.alt v) := by
  rcases D.alt_cases v with e|e
  · rw [e]
    exact open_layer (mem_filter.mp D.shape.double).1
  rw [e]
  exact D.mate_open v

lemma alt_claim (v) : Claim A k t y (D.alt v) := by
  rcases D.alt_cases v with e|e
  · rw [e]
    exact Or.inl (Or.inl D.shape.base)
  rw [e]
  exact Or.inr ⟨.input (D.label v),D.reads v,D.reads v,v.val,D.ne v,D.arm v,receives v⟩

lemma succ_claim (v) : Claim A k t y (D.succ v) :=
  Or.inr ⟨.gate v.val,D.sends v,Or.inr ⟨reserved_user D.mem (receives v),receives v⟩⟩

lemma mate_present (v) : D.mate v ∈ univ.image D.alt := by
  by_cases h : D.Repeated v
  · obtain ⟨nh,r,ne,e⟩ := h
    have nr : ¬ D.Repeated r := fun d => d.1 (D.one_out ne nh)
    exact mem_image.mpr ⟨r,mem_univ _,(ite_eq_right nr).trans e.symm⟩
  exact mem_image.mpr ⟨v,mem_univ _,ite_eq_right h⟩

lemma alt_inj (f : Rigid A) : Function.Injective D.alt := by
  intro v w e
  by_contra ne
  unfold alt at e
  split at e
  next a =>
    split at e
    next b => exact b.1 (D.one_out ne a.1)
    exact D.mate_ne_merge w e.symm
  next a =>
    split at e
    · exact D.mate_ne_merge v e
    next b =>
      have hv : v.val ∈ rows A k t y := Classical.byContradiction fun h =>
        a ⟨h,w,ne,e⟩
      have hw : w.val ∈ rows A k t y := Classical.byContradiction fun h =>
        b ⟨h,v,Ne.symm ne,e.symm⟩
      exact ne (D.same_mate e hv hw f)

lemma shared_leaf (e : D.Repeated v) : Leaf A k t y (D.mate v) := by
  obtain ⟨hn,u,ne,h⟩ := e
  rw [h]
  exact D.inner_mate (D.one_out ne hn)

end Fan

end QGCT.Quantum.Tripod
