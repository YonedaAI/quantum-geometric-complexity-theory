module

public import QGCT.Catalog.SATArea
public import CslibFrontier.Computability.Machines.Turing.MultiTape.CrossingSequence

/-!
# Disjoint reject transcripts on the actual sequential input model

Only the selected rejecting computations need time and space bounds.
On the mixed words it suffices that one of the two possible splices
has no rejecting computation. The standard CSLib crossing sequence
and canonical finite snapshot encoding apply to these runs.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

def costBits (k : ℕ) (Q : Type) (T S : ℕ) :=
  snapshotBitBudget k Q (min S (k*(T+1)))

structure Rejects (M : MultiTapeTM k Bool Q) (p T S : ℕ) (R : Finset (Name d)) : Prop where
  runs : ∀ i ∈ R, M.ComputesInTimeAndSpace (sample p i i) [false] T S
  sound : ∀ i ∈ R, ∀ j ∈ R, M.Computes (sample p i j) [false] →
    M.Computes (sample p j i) [false] → i = j

variable (H : Rejects M p T S R)

include H in
theorem Rejects.mixed {a : Position d} (i j : ↥R)
    (hh : side a i.val = side a j.val)
    (hc : crossingSeq M (sample p i.val i.val) T (cut p a) =
      crossingSeq M (sample p j.val j.val) T (cut p a)) :
    M.Computes (sample p i.val j.val) [false] := by
  obtain ⟨h₁,h₂⟩ := (H.runs _ i.property).runFrom_of_le le_rfl
  obtain ⟨h₃,h₄⟩ := (H.runs _ j.property).runFrom_of_le le_rfl
  have he := cutAndPaste_computes M ((sample_length p i.val i.val).trans
    (sample_length p j.val j.val).symm) (cut_bounds p a).1
    (by rw [sample_length]; exact (cut_bounds p a).2) h₁ h₂ h₃ h₄ hc
  rw [side_splice p hh] at he
  exact he

def Rejects.snapshots (a : Position d) (i : ↥R) :
    List {s : WorkOutputSnap k Bool Q // SnapshotFits (min S (k*(T+1))) s} :=
  (crossingTimes M (sample p i.val i.val) T (cut p a)).map fun t =>
    ⟨_,snapshotFits_runFrom M (H.runs _ i.property) (t+1)⟩

def Rejects.record (a : Position d) (i : ↥R) :
    List (CanonicalSnapshot k Q (min S (k*(T+1)))) :=
  (H.snapshots a i).map (encodeSnap _)

theorem Rejects.injective (a : Position d) :
    Function.Injective (fun i : ↥R => (side a i.val,H.record a i)) := by
  intro i j he
  obtain ⟨hs,hc⟩ := Prod.mk.inj he
  have hx := List.map_injective_iff.mpr (encodeSnap_injective _) hc
  have hu : crossingSeq M (sample p i.val i.val) T (cut p a) =
      crossingSeq M (sample p j.val j.val) T (cut p a) := by
    simpa only [snapshots,List.map_map,Function.comp_def,crossingSeq] using
      congrArg (List.map Subtype.val) hx
  exact Subtype.ext (H.sound _ i.property _ j.property
    (H.mixed i j hs hu) (H.mixed j i hs.symm hu.symm))

theorem Rejects.length (a : Position d) (i : ↥R) :
    (H.record a i).length = crossingCount M (sample p i.val i.val) T (cut p a) := by
  simp [record,snapshots,crossingCount]

theorem Rejects.moves (i : ↥R) :
    ∑ a : Position d, (H.record a i).length ≤ moveStepCount M (sample p i.val i.val) T := by
  have hh := sum_crossingCount_le_moveStepCount M (sample p i.val i.val) T
    (univ.image (@cut d p))
  rw [sum_image (cut_inj p).injOn] at hh
  simpa only [length] using hh

end QGCT.Catalog.Split
