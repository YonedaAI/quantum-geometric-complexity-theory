module

public import QGCT.Quantum.EscapeTruth
public import QGCT.Quantum.SurplusPair

/-!
# A monotone region with controlled boundary gates

The control label is allowed a single boundary use and arbitrarily many uses elsewhere. The two-use case requires precisely those two readers. A direct output of the region is excluded separately.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

variable {n k : ℕ} {C : Circuit signature n 1} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical

/-- Signals from i enter the binary gates P or are intercepted directly.
Every exit from P
meets a binary reader in B with one raw control input. Whenever a
control is shared by two boundary gates these are its only readers. -/
structure Barrier (C : Circuit signature n 1) (i : Fin n) (P B : Finset (Fin C.size)) where
  label : Fin C.size → Fin n
  parent : Fin C.size → Wire n C.size
  raw : ∀ g, Reads C i g → g ∈ P ∨ g ∈ B
  not_target : ∀ {g}, g ∈ B → label g ≠ i
  mono : ∀ g ∈ P, Binary C g
  exit : ∀ g ∈ P, ∀ h, Feeds C g h → h ∉ P → h ∈ B
  outside : ∀ g ∈ B, g ∉ P
  inside : ∀ g ∈ B, parent g = .input i ∨ ∃ h ∈ P, parent g = .gate h
  pair : ∀ g ∈ B, Pair C g (.input (label g)) (parent g)
  limit : ∀ g ∈ B, ∀ h ∈ B, g ≠ h → label g = label h →
    ∀ r, Reads C (label g) r → r = g ∨ r = h

namespace Barrier

variable (D : Barrier C i P B)

def shared (j : Fin n) := ∃ g ∈ B, ∃ h ∈ B, g ≠ h ∧ D.label g = j ∧ D.label h = j

def inbound (g : Fin C.size) (x : BitString n) := traceAt C x (D.parent g)

lemma preserve (hg : g ∈ B) (hi : x i = y i)
    (hs : ∀ r, r < g → sig C r x = sig C r y) :
    D.inbound g x = D.inbound g y := by
  unfold inbound
  rcases D.inside g hg with e|⟨r,_,e⟩
  · rw [e]
    exact hi
  rw [e]
  exact hs _ (before (e ▸ (D.pair _ hg).right : Wire.gate r ∈ args C g))

lemma shared_gate (hj : D.shared j) (e : Reads C j g) : g ∈ B ∧ D.label g = j := by
  obtain ⟨r,hr,h,hh,ne,rfl',rfl⟩ := hj
  rcases D.limit r hr h hh ne rfl' g (rfl'.symm ▸ e) with rfl|rfl
  · exact ⟨hr,rfl'⟩
  exact ⟨hh,rfl⟩

lemma mate (_hg : g ∈ B) (hs : D.shared (D.label g)) :
    ∃ h ∈ B, g ≠ h ∧ D.label g = D.label h := by
  obtain ⟨r,hr,h,hh,ne,er,eh⟩ := hs
  by_cases e : g = r
  · exact ⟨h,hh,by omega,eh.symm⟩
  exact ⟨r,hr,e,er.symm⟩

lemma mate_unique (hg : g ∈ B) (hh : h ∈ B) (ne : g ≠ h) (e : D.label g = D.label h)
    (hr : r ∈ B) (nr : g ≠ r) (er : D.label g = D.label r) : h = r :=
  ((D.limit g hg h hh ne e r (er.symm ▸ (D.pair _ hr).left)).resolve_left nr.symm).symm

/-- Agreement includes a prescribed value at the earlier of two
shared readers. This permits the second reader to adjust the control. -/
def good (x y : BitString n) (g : Fin C.size) :=
  (g ∈ P → sig C g x ≤ sig C g y) ∧
  (g ∉ P → sig C g x = sig C g y) ∧
  (g ∈ B → ∀ h ∈ B, g < h → D.label g = D.label h →
    sig C g x = required (bit C g) (bit C h) (D.inbound g x) (D.inbound g y))

def upto (x y : BitString n) (k : ℕ) :=
  ∀ g : Fin C.size, g.val < k → D.good x y g

lemma barrier_mono (hu : D.upto x y g.val) (hg : g ∈ B) (hi : x i ≤ y i) :
    D.inbound g x ≤ D.inbound g y := by
  unfold inbound
  rcases D.inside g hg with e|⟨r,hr,e⟩
  · rw [e]
    exact hi
  rw [e]
  exact (hu r (before (e ▸ (D.pair _ hg).right : Wire.gate r ∈ args C g))).1 hr

end Barrier

end QGCT.Quantum.Escape
