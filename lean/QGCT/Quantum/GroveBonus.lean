module

public import QGCT.Quantum.GroveForce

/-!
# A distinct additional payment for each terminal user

Once every leaf is forced, so is the latest gate. If a user of the
latest gate belongs to a reader pair, both arguments of that user are
now fixed. Count its successor. Distributivity distinguishes any two
such successors.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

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

open QGCT.Quantum.Tripod (inner open_layer Preset Redundant)
open QGCT.Quantum.Basin (block peaks links piece_sub connected joined
  separate unique same in_layer not_reserved Leaf Owner Core leaves owners rows
  mem_leaves mem_owners rows_core rows_direct leaves_rows)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

/-- When the user is already in the reader pairs, advance the claim
to its immediate successor. -/
def Transfer (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y r g : Fin C.size) :=
  Feeds C y r ∧ ((r ∉ rows A k t y ∧ g = r) ∨ (r ∈ rows A k t y ∧ Feeds C r g))

def Bonus (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y g : Fin C.size) :=
  ∃ r, Transfer A k t y r g

lemma Transfer.later (e : Transfer A k t y r g) : y < g := by
  have he := before e.1
  rcases e.2 with ⟨_,rfl⟩|⟨_,h⟩
  · exact he
  exact he.trans (before h)

lemma Transfer.redundant {v : BitString (m*m)} {c : Bool}
    (e : Transfer A k t y r g)
    (fixed : Preset C v (owners A k t y) (.gate y) c) :
    Redundant C v (owners A k t y) g := by
  rcases e.2 with ⟨_,rfl⟩|⟨hr,er⟩
  · exact fixed.saved e.1
  obtain ⟨i,hi,ei⟩ := mem_first.mp hr
  have hp := ((retained (mem_owners.mp hi).1).open1 ei).binary.both ei e.1
    (by intro h;contradiction)
  exact ((Tripod.preset_input C hi (show v i = v i from rfl)).pair fixed hp).saved er

include f

lemma nonreserved (hr : r ∈ rows A k t y) (e : Feeds C r g) : g ∉ reserved A := by
  intro he
  obtain ⟨_,a⟩ := Reclaim.arm f he
  obtain ⟨i,hi,ei⟩ := mem_first.mp hr
  exact a.no_private e (f.seed_sole (retained (mem_owners.mp hi).1) ei e)
    ((retained (mem_owners.mp hi).1).open1 ei)

lemma Transfer.valid (hy : y ∈ terminals A k t) (e : Transfer A k t y r g) :
    OpenGate A g ∧ g ∉ core A k t y := by
  have h : g ∉ block A k t y := fun h => e.later.not_ge (latest hy h)
  rcases e.2 with ⟨hn,rfl⟩|⟨hr,er⟩
  · exact ⟨Reclaim.clear f (reserved_user hy e.1),notMem_union.mpr ⟨hn,h⟩⟩
  obtain ⟨i,hi,ei⟩ := mem_first.mp hr
  exact ⟨(retained (mem_owners.mp hi).1).open2 ei er,notMem_union.mpr
    ⟨fun a => nonreserved f hr er (mem_union_left _ (rows_direct a)),h⟩⟩

lemma transfer (e : Feeds C y r) : ∃ g, Transfer A k t y r g := by
  by_cases h : r ∈ rows A k t y
  · obtain ⟨i,hi,ei⟩ := mem_first.mp h
    obtain ⟨g,eg⟩ := ((retained (mem_owners.mp hi).1).open1 ei).next f.normal
    exact ⟨g,e,Or.inr ⟨h,eg⟩⟩
  exact ⟨r,e,Or.inl ⟨h,rfl⟩⟩

lemma injective (hy : y ∈ terminals A k t) (e : Transfer A k t y r g)
    (h : Transfer A k t y s g) : r = s := by
  rcases e.2 with ⟨_,rfl⟩|⟨hr,er⟩
  · rcases h.2 with ⟨_,eq⟩|⟨hs,es⟩
    · exact eq
    exact (nonreserved f hs es (reserved_user hy e.1)).elim
  rcases h.2 with ⟨_,eq⟩|⟨hs,es⟩
  · exact (nonreserved f hr er (eq.symm ▸ reserved_user hy h.1)).elim
  obtain ⟨i,hi,ei⟩ := mem_first.mp hr
  obtain ⟨j,hj,ej⟩ := mem_first.mp hs
  have si := retained (mem_owners.mp hi).1
  have sj := retained (mem_owners.mp hj).1
  exact Classical.byContradiction (fun ne =>
    Tripod.distinct f.normal (si.open1 ei).binary (sj.open1 ej).binary
      (si.open2 ei er).binary ei ej e.1 h.1 er es ne (f.seed_sole si ei er) (si.open1 ei).out)

lemma two_bonus (hy : y ∈ terminals A k t) : ∃ g h, g ≠ h ∧ Bonus A k t y g ∧ Bonus A k t y h := by
  have op := open_layer (in_layer (in_block hy))
  obtain ⟨r,er⟩ := op.next f.normal
  obtain ⟨_,a⟩ := Reclaim.arm f (reserved_user hy er)
  have hn : ¬ Sole C y r := fun h => a.no_private er h op
  unfold Sole at hn
  push Not at hn
  obtain ⟨s,es,ne⟩ := hn
  obtain ⟨g,hg⟩ := transfer (k:=k) (t:=t) f er
  obtain ⟨h,hh⟩ := transfer (k:=k) (t:=t) f es
  exact ⟨g,h,fun he => ne (injective f hy hh (he ▸ hg)),⟨r,hg⟩,s,hh⟩

end QGCT.Quantum.Grove
