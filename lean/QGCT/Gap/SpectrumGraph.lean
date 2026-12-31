module

public import QGCT.Gap.SpectrumPorts

/-!
# A simple graph with three colors and two extra edges per equation

Each group of three consecutive vertices has one edge of
each two-color type at each vertex. At the occurrence of
the distinguished variable a single red edge fixes its value.
A three-color edge joins the two halves of each equation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate.Lists

namespace Network

variable [Fintype V] [Fintype E] {A : System V E}

def left : Edge V E → Point V E
  | .inl (i,j) => if j = 0 ∨ j = 3 then node i 0
    else if j = 1 ∨ j = 4 then node i 1 else node i 2
  | .inr (e,j) => if j = 0 then gate e 0 else gate e 2

def right (A : System V E) : Edge V E → Point V E
  | .inl (i,j) => if j = 0 then node i 1 else if j = 1 then node i 2
    else if j = 2 then node ((ring A).next i) 0
    else if j = 3 then terminal i 0 else if j = 4 then terminal i 1 else terminal i 2
  | .inr (e,j) => if j = 0 then gate e 1 else gate e 0

def allowed (A : System V E) (d : Edge V E) (c : Color) :=
  match d with
  | .inl (i,j) => if j = 0 ∨ j = 5 then c ≠ 0 else if j = 1 then c ≠ 2
    else if j = 3 then c ≠ 2 ∧ (i = origin A.unit → c = 0) else c ≠ 1
  | .inr (_,j) => j = 0 ∨ c ≠ 1

omit [Fintype V] [Fintype E] in
@[simp] theorem node_eq {i r : Occ V E} {j s : Fin 3} :
    node i j = node r s ↔ i = r ∧ j = s := by simp [node]

omit [Fintype V] [Fintype E] in
@[simp] theorem gate_eq {e r : E} {j s : Fin 3} :
    gate (V:=V) e j = gate r s ↔ e = r ∧ j = s := by simp [gate]

omit [Fintype V] [Fintype E] in
@[simp] theorem node_gate (i : Occ V E) (e : E) (j s : Fin 3) :
    node i j ≠ gate e s := by simp [node,gate]

omit [Fintype V] [Fintype E] in
@[simp] theorem gate_node (i : Occ V E) (e : E) (j s : Fin 3) :
    gate e s ≠ node i j := (node_gate i e j s).symm

variable (A)

theorem proper (d : Edge V E) : left d ≠ right A d := by
  rcases d with ⟨i,j⟩|⟨e,j⟩ <;> fin_cases j <;> simp [left,right]

set_option maxHeartbeats 600000 in
theorem simple (d f : Edge V E) (hl : left d = left f)
    (hr : right A d = right A f) : d = f := by
  rcases d with ⟨i,j⟩|⟨e,j⟩ <;> rcases f with ⟨r,s⟩|⟨p,s⟩ <;>
    fin_cases j <;> fin_cases s <;> simp [left,right] at hl hr ⊢ <;> grind

set_option maxHeartbeats 600000 in
theorem directed (d f : Edge V E) (hl : left d = right A f) :
    right A d ≠ left f := by
  rcases d with ⟨i,j⟩|⟨e,j⟩ <;> rcases f with ⟨r,s⟩|⟨p,s⟩ <;>
    fin_cases j <;> fin_cases s <;> simp [left,right] at hl ⊢

def graph : Separate.Lists.Graph (Dim V E) (Point V E) (Edge V E) where
  left := left
  right := right A
  proper := proper A
  simple := simple A
  directed := directed A
  vertex v := encode V E (.inl v)
  dye c := encode V E (.inr c)
  injective := fun _ _ he => Sum.inl.inj ((encode V E).injective he)
  separated := by simp
  distinct := fun _ _ he => Sum.inr.inj ((encode V E).injective he)
  allowed := allowed A

end Network

end QGCT.Gap.Cover.Spectrum
