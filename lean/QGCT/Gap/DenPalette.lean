module

public import QGCT.Gap.DenColoring

/-!
# A list edge coloring with forced dyadic weights

Within each stage a three-color edge joins two vertices.
Two equal red weights enter one side. At the other side
these appear as one red weight of twice that size and a
green weight of the original size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}



abbrev Vertex (k : ℕ) := (Fin k × Fin 6) ⊕ Fin (k+1)
abbrev Edge (k : ℕ) := Fin k × Fin 8
abbrev Size (k : ℕ) := 7*k+4

def encode (k : ℕ) : Vertex k ⊕ Color ≃ Fin (Size k) :=
  Fintype.equivFinOfCardEq (by simp [Size,Vertex,Color]; ring)

abbrev node (i : Fin k) (t : Fin 6) : Vertex k := .inl (i,t)
abbrev link (j : Fin (k+1)) : Vertex k := .inr j

def left (e : Edge k) : Vertex k :=
  let (i,j) := e
  if j = 0 then node i 0 else if j = 1 then node i 0 else if j = 2 then node i 0
  else if j = 3 then node i 2 else if j = 4 then node i 3 else if j = 5 then node i 1
  else if j = 6 then node i 1 else link i.castSucc

def right (e : Edge k) : Vertex k :=
  let (i,j) := e
  if j = 0 then node i 1 else if j = 1 then node i 2 else if j = 2 then node i 3
  else if j = 3 then node i 3 else if j = 4 then node i 4 else if j = 5 then link i.castSucc
  else if j = 6 then link i.succ else node i 5

def list (e : Edge k) (c : Color) : Prop :=
  let (i,j) := e
  if j = 0 then True else if j = 1 then c ≠ 2 else if j = 2 then c ≠ 1
  else if j = 3 then c ≠ 2 else if j = 4 then c ≠ 0
  else if j = 5 then c ≠ 2 ∧ (i.val = 0 → c = 0)
  else if j = 6 then c ≠ 0 else c ≠ 1

theorem proper (e : Edge k) : left e ≠ right e := by
  obtain ⟨i,j⟩ := e
  fin_cases j <;> simp [left,right,node,link]

set_option maxHeartbeats 800000 in
theorem simple (e f : Edge k) (hl : left e = left f) (hr : right e = right f) : e = f := by
  obtain ⟨i,j⟩ := e
  obtain ⟨r,s⟩ := f
  fin_cases j <;> fin_cases s <;> simp [left,right,node,link] at hl hr ⊢ <;> grind

set_option maxHeartbeats 800000 in
theorem directed (e f : Edge k) (hl : left e = right f) : right e ≠ left f := by
  obtain ⟨i,j⟩ := e
  obtain ⟨r,s⟩ := f
  fin_cases j <;> fin_cases s <;> simp [left,right,node,link] at hl ⊢

def graph (k : ℕ) : Graph (Size k) (Vertex k) (Edge k) where
  left := left
  right := right
  proper := proper
  simple := simple
  directed := directed
  vertex v := encode k (.inl v)
  dye c := encode k (.inr c)
  injective := fun _ _ he => Sum.inl.inj ((encode k).injective he)
  separated := by simp
  distinct := fun _ _ he => Sum.inr.inj ((encode k).injective he)
  allowed := list

theorem graph_size (k : ℕ) : (graph k).size = (graph k).family.card + 8*k := by
  simp [Graph.size,Edge,Nat.mul_comm]

end QGCT.Gap.Cover.Separate.Lists.Dyadic
