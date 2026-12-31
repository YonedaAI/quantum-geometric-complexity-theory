module

public import QGCT.Gap.BranchMajority

/-!
# Minimal generating gate sets for Boolean outputs

A generating set is interpreted by least closure. This lets one
delete dead operations, choose a first gate among an arbitrary
subfamily and project the remaining computation without storing
an order or multiplicities. Constants are allowed at zero cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

abbrev Bit (n : ℕ) := BooleanFunction n

def inv {n : ℕ} (u : Bit n) : Bit n := fun x => !(u x)

/-- The absorbing bit is false for AND and true for OR. -/
def op (s a b : Bool) := if a = s then s else b

def join {n : ℕ} (s : Bool) (u v : Bit n) : Bit n := fun x => op s (u x) (v x)

inductive Node (n : ℕ) where
  | flip (u : Bit n)
  | pair (s : Bool) (u v : Bit n)

variable {n : ℕ} {u v f : Bit n} {s : Bool} {I : Finset (Bit n)} {D T : Finset (Node n)}
  {g h : Node n} {S : Pool n}

def Node.args : Node n → Finset (Bit n)
  | .flip a => {a}
  | .pair _ a b => {a,b}

def Node.out : Node n → Bit n
  | .flip a => inv a
  | .pair t a b => join t a b

def Fixed (u : Bit n) := ∃ b, u = fun _ => b
def Source (I : Finset (Bit n)) (u : Bit n) := u ∈ I ∨ Fixed u

structure Closed (I : Finset (Bit n)) (D : Finset (Node n)) (S : Pool n) : Prop where
  start : ∀ u, Source I u → u ∈ S
  step : ∀ g ∈ D, (∀ u ∈ g.args, u ∈ S) → g.out ∈ S

def Span (I : Finset (Bit n)) (D : Finset (Node n)) : Pool n :=
  {u | ∀ S, Closed I D S → u ∈ S}

theorem start (h : Source I u) : u ∈ Span I D := fun _ hs => hs.start u h

theorem step (hg : g ∈ D) (h : ∀ u ∈ g.args, u ∈ Span I D) : g.out ∈ Span I D :=
  fun _ hs => hs.step g hg fun u hu => h u hu _ hs

theorem span_closed (I : Finset (Bit n)) (D : Finset (Node n)) :
    Closed I D (Span I D) := ⟨fun _ => start,fun _ => step⟩

theorem span_mono (h : T ⊆ D) : Span I T ⊆ Span I D := by
  intro f hf
  exact hf _ ⟨fun _ => start,fun _ hg => step (h hg)⟩

theorem span_empty (h : u ∈ Span I ∅) : Source I u :=
  h {v | Source I v} ⟨fun _ hh => hh,by simp⟩

structure Essential (I : Finset (Bit n)) (D : Finset (Node n)) (f : Bit n) : Prop where
  generates : f ∈ Span I D
  minimal : ∀ T ⊆ D, f ∈ Span I T → D ⊆ T

namespace Essential

variable (hD : Essential I D f)
include hD

theorem indispensable (hg : g ∈ D) : f ∉ Span I (D.erase g) :=
  fun h => notMem_erase _ _ (hD.minimal _ (erase_subset _ _) h hg)

theorem fresh (hg : g ∈ D) : ¬Source I g.out := by
  intro h
  apply hD.indispensable hg
  apply hD.generates
  refine ⟨fun _ => start,?_⟩
  intro b hb hu
  by_cases he : b = g
  · subst b
    exact start h
  exact step (mem_erase.mpr ⟨he,hb⟩) hu

theorem new (hg : g ∈ D) : g.out ∉ g.args := by
  intro h
  apply hD.indispensable hg
  apply hD.generates
  refine ⟨fun _ => start,?_⟩
  intro b hb hu
  by_cases he : b = g
  · subst b
    exact hu _ h
  exact step (mem_erase.mpr ⟨he,hb⟩) hu

theorem used (hg : g ∈ D) (he : f ≠ g.out) : ∃ b ∈ D, g.out ∈ b.args := by
  by_contra! hn
  apply hD.indispensable hg
  have hf : f ∈ insert g.out (Span I (D.erase g)) := by
    apply hD.generates
    refine ⟨fun _ h => Set.mem_insert_of_mem _ (start h),?_⟩
    intro b hb hu
    by_cases hbg : b = g
    · subst b
      exact Set.mem_insert _ _
    refine Set.mem_insert_of_mem _ (step (mem_erase.mpr ⟨hbg,hb⟩) ?_)
    intro u hu'
    exact (Set.mem_insert_iff.mp (hu u hu')).resolve_left
      (fun eh => hn b hb (eh ▸ hu'))
  exact (Set.mem_insert_iff.mp hf).resolve_left he

theorem first (ht : T.Nonempty) (hs : T ⊆ D) :
    ∃ b ∈ T, ∀ u ∈ b.args, u ∈ Span I (D \ T) := by
  by_contra! hn
  have hf : f ∈ Span I (D \ T) := by
    apply hD.generates
    refine ⟨fun _ => start,?_⟩
    intro b hb hu
    by_cases he : b ∈ T
    · obtain ⟨u,h₁,h₂⟩ := hn b he
      exact (h₂ (hu u h₁)).elim
    exact step (mem_sdiff.mpr ⟨hb,he⟩) hu
  obtain ⟨b,hb⟩ := ht
  exact (mem_sdiff.mp (hD.minimal _ sdiff_subset hf (hs hb))).2 hb

theorem initial (hd : D.Nonempty) : ∃ b ∈ D, ∀ u ∈ b.args, Source I u := by
  obtain ⟨b,hb,hu⟩ := hD.first hd Finset.Subset.rfl
  rw [sdiff_self] at hu
  exact ⟨b,hb,fun _ h => span_empty (hu _ h)⟩

end Essential

end QGCT.Gap.Slices.Full
