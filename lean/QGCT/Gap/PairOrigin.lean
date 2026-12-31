module

public import QGCT.Gap.PairProgram

/-!
# Tracing directional separations before fanout

The target is required to match a specified graph only
on singleton and pair rows of designated coordinates.
The remaining rows may encode any function.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

def Below (E : V → V → Prop) (i j : V) := ∀ k, E i k → E j k

structure Pattern (V : Type) (n : ℕ) where
  coord : V ↪ Fin n
  edge : V → V → Prop
  twins : ∀ i j, Below edge i j → Below edge j i → i = j
  other : ∀ i j, edge i j → ∃ k, edge i k ∧ ¬ Below edge j k
  escapes : ∀ i j, ∃ k, edge j k ∧ ¬ Below edge i k

structure Reads (G : Pattern V n) (f : Wire n) : Prop where
  point : ∀ i, f (PairTests.point (G.coord i)) = false
  pair : ∀ i j, f (line (G.coord i) (G.coord j)) = true ↔ G.edge i j

def Lit (G : Pattern V n) (i : V) (x : Wire n) := x (point (G.coord i)) = true


variable {G : Pattern V n} {x y z f : Wire n} {i j : V}
variable {P : Scheme (rows G.coord)}

theorem in_point (G : Pattern V n) (i : V) : rows G.coord (point (G.coord i)) :=
  Or.inr (Or.inl ⟨_,rfl⟩)

theorem in_line (G : Pattern V n) (i j : V) : rows G.coord (line (G.coord i) (G.coord j)) :=
  Or.inr (Or.inr ⟨_,_,rfl⟩)

theorem live_origin (P : Scheme (rows G.coord)) (i : V) :
    P.Origin (source (G.coord i)) (Lit G i) := by
  have h := directed (P:=P) (i:=G.coord i) (in_point G i) (Or.inl rfl)
    (by intro j hj _; simpa [point] using hj)
  constructor
  · intro x hx ht
    exact h.input _ hx ⟨ht,low (P.inp hx) (Or.inl rfl)⟩
  intro x hx ht
  obtain ⟨y,hy,he⟩ := h.gate _ hx ⟨ht,low (P.node hx) (Or.inl rfl)⟩
  exact ⟨y,hy,he.1⟩

theorem edge_origin (P : Scheme (rows G.coord)) (i j : V) :
    P.Origin (source (G.coord i)) (drop (line (G.coord i) (G.coord j)) (point (G.coord j))) := by
  apply directed (in_line G i j) (in_point G j)
  intro l hl ht
  simp only [line,point,decide_eq_true_iff,decide_eq_false_iff_not] at hl ht
  exact hl.resolve_right ht

theorem lit_line (hx : x ∈ P.all) (h : Lit G i x) (j : V) :
    x (line (G.coord i) (G.coord j)) = true := by
  by_contra! hn
  have ha := directed (P:=P) (i:=G.coord i) (in_point G i) (in_line G i j)
    (by intro l hl _; simpa [point] using hl)
  let hc := Net.Corridor.beginAt P (mem_base.mpr ⟨G.coord i,rfl⟩)
  have hs := hc.forces ha hx ⟨h,by simpa using hn⟩ (notMem_empty _)
  simpa [source,line] using hs.1.2

theorem corridor (ht : P.Trimmed f) (hf : Reads G f)
    (c : P.Corridor (source (G.coord i)) x) (hj : Lit G j x) :
    Below G.edge i j := by
  intro k hk
  by_contra hn
  have ha := directed (P:=P) (i:=G.coord i) (in_line G i k) (in_line G j k)
    (by
      intro l hs ht
      simp only [line,decide_eq_true_iff,decide_eq_false_iff_not] at hs ht
      exact hs.resolve_right fun h => ht (Or.inr h))
  have hu := c.root ht ha ⟨(hf.pair i k).mpr hk,Bool.eq_false_iff.mpr (mt (hf.pair j k).mp hn)⟩
  exact Bool.noConfusion ((lit_line c.endpoint hj k).symm.trans hu.2)

def Start (P : Scheme (rows G.coord)) (i : V) (x : Wire n) :=
  Nonempty (P.Corridor (source (G.coord i)) x) ∧ Lit G i x

theorem Start.unique (ht : P.Trimmed f) (hf : Reads G f) (h : Start P i x) (k : Start P j x) :
    i = j :=
  G.twins i j (corridor ht hf h.1.some k.2) (corridor ht hf k.1.some h.2)

end QGCT.Gap.PairTests
