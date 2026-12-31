module

public import QGCT.Gap.SpectrumCycles

/-!
# Incidence graph for addition systems

Each variable and each of the three positions in every
equation is represented by an occurrence. Place three vertices
at each occurrence, with one free edge at each vertex.
Occurrences of the same variable lie on one common cycle.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate.Lists

namespace Network

abbrev Occ (V E : Type) := V ⊕ E × Fin 3
abbrev Port (V E : Type) := Occ V E × Fin 3
abbrev Point (V E : Type) := Port V E ⊕ Port V E ⊕ E × Fin 3
abbrev Edge (V E : Type) := (Occ V E × Fin 6) ⊕ E × Fin 2

abbrev origin (v : V) : Occ V E := .inl v
abbrev slot (e : E) (j : Fin 3) : Occ V E := .inr (e,j)
abbrev node (i : Occ V E) (j : Fin 3) : Point V E := .inl (i,j)
abbrev leaf (i : Occ V E) (j : Fin 3) : Point V E := .inr (.inl (i,j))
abbrev gate (e : E) (j : Fin 3) : Point V E := .inr (.inr (e,j))
abbrev near (i : Occ V E) (j : Fin 6) : Edge V E := .inl (i,j)
abbrev far (e : E) (j : Fin 2) : Edge V E := .inr (e,j)

def source (A : System V E) : Occ V E → V
  | .inl v => v
  | .inr (e,j) => if j = 0 then A.x e else if j = 1 then A.y e else A.z e

def terminal (i : Occ V E) (j : Fin 3) : Point V E :=
  match i with
  | .inl _ => leaf i j
  | .inr (e,r) =>
    if r = 0 ∧ j = 0 then gate e 0
    else if r = 1 ∧ j = 1 then gate e 2
    else if r = 1 ∧ j = 2 then gate e 1
    else if r = 2 ∧ j = 0 then gate e 1
    else leaf i j

@[simp] theorem node_terminal (i r : Occ V E) (j s : Fin 3) :
    node i j ≠ terminal r s := by
  cases r <;> simp only [terminal] <;> (try split_ifs) <;> simp [node,leaf,gate]

@[simp] theorem terminal_node (i r : Occ V E) (j s : Fin 3) :
    terminal r s ≠ node i j := (node_terminal i r j s).symm

theorem leaf_unique (i r : Occ V E) (j s : Fin 3)
    (h : leaf i j = terminal r s) : r = i ∧ s = j := by
  cases r <;> simp only [terminal] at h <;> (try split_ifs at h) <;>
    simp [leaf,gate] at h <;> exact ⟨h.1.symm,h.2.symm⟩

theorem terminal_a (e : E) (i : Occ V E) (j : Fin 3) :
    gate e 0 = terminal i j ↔ i = slot e 0 ∧ j = 0 := by
  rcases i with v | ⟨r,s⟩
  · simp [terminal,leaf,gate,slot]
  fin_cases s <;> fin_cases j <;> simp [terminal,leaf,gate,slot,eq_comm]

theorem terminal_b (e : E) (i : Occ V E) (j : Fin 3) :
    gate e 1 = terminal i j ↔ (i = slot e 1 ∧ j = 2) ∨ (i = slot e 2 ∧ j = 0) := by
  rcases i with v | ⟨r,s⟩
  · simp [terminal,leaf,gate,slot]
  fin_cases s <;> fin_cases j <;> simp [terminal,leaf,gate,slot,eq_comm]

theorem terminal_flip (e : E) (i : Occ V E) (j : Fin 3) :
    gate e 2 = terminal i j ↔ i = slot e 1 ∧ j = 1 := by
  rcases i with v | ⟨r,s⟩
  · simp [terminal,leaf,gate,slot]
  fin_cases s <;> fin_cases j <;> simp [terminal,leaf,gate,slot,eq_comm]

variable [Fintype V] [Fintype E]

def ring (A : System V E) := cycles (source A)

abbrev Dim (V E : Type) [Fintype V] [Fintype E] :=
  6 * Fintype.card V + 21 * Fintype.card E + 3

def encode (V E : Type) [Fintype V] [Fintype E] :
    Point V E ⊕ Color ≃ Fin (Dim V E) :=
  Fintype.equivFinOfCardEq (by simp [Point,Port,Occ,Color,Dim]; ring)

theorem edges (V E : Type) [Fintype V] [Fintype E] :
    Fintype.card (Edge V E) = 6 * Fintype.card V + 20 * Fintype.card E := by
  simp [Edge,Occ]; ring

end Network

end QGCT.Gap.Cover.Spectrum
