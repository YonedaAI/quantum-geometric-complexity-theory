module

public import QGCT.Catalog.SATReplay
public import QGCT.Catalog.SATParityScale

/-!
# A rectangle partition at each cut of the middle padding

Every implemented panel entry has a verdict and a canonical finite
crossing word. Grouping by the two gives disjoint rectangles, without
any assumption that the verdicts agree with SAT.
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

namespace Parity

open Matrix

variable {q : ℕ}

abbrev Point (d : ℕ) := BitString d × BitString d

def input (p q : ℕ) (z : Point d) := word p q z.1 z.2

def Panel (M : MultiTapeTM k Bool Q) (p q : ℕ) (g : Point d → Bool) (T S : ℕ) :=
  ∀ z : Point d, M.ComputesInTimeAndSpace (input p q z) [g z] T S

variable {g : Point d → Bool} (H : Panel M p q g T S)

abbrev Alphabet (k : ℕ) (Q : Type) (T S : ℕ) := CanonicalSnapshot k Q (min S (k*(T+1)))
abbrev Stamp (k : ℕ) (Q : Type) (T S : ℕ) := Bool × List (Alphabet k Q T S)

def Panel.live (r : Mark p q) (z : Point d) :
    List {s : WorkOutputSnap k Bool Q // SnapshotFits (min S (k*(T+1))) s} :=
  (crossingTimes M (input p q z) T (cut d r)).map fun t =>
    ⟨_,snapshotFits_runFrom M (H z) (t+1)⟩

theorem Panel.live_eq (r : Mark p q) (z : Point d) :
    (H.live r z).map Subtype.val = crossingSeq M (input p q z) T (cut d r) := by
  simp only [live,List.map_map,Function.comp_def,crossingSeq]

def Panel.stamp (r : Mark p q) (z : Point d) : Stamp k Q T S :=
  (g z,(H.live r z).map (encodeSnap _))

theorem Panel.equal (r : Mark p q) (x y : Point d) :
    H.stamp r x = H.stamp r y ↔
      g x = g y ∧ crossingSeq M (input p q x) T (cut d r) =
        crossingSeq M (input p q y) T (cut d r) := by
  rw [← H.live_eq,← H.live_eq,stamp,stamp,Prod.mk.injEq]
  rw [(List.map_injective_iff.mpr (encodeSnap_injective _)).eq_iff,
    (List.map_injective_iff.mpr Subtype.val_injective).eq_iff]

theorem Panel.mix (r : Mark p q) {x y : Point d} (he : H.stamp r x = H.stamp r y) :
    H.stamp r (x.1,y.2) = H.stamp r x := by
  obtain ⟨hg,htr⟩ := (H.equal _ _ _).mp he
  have hs (x : Point d) : Trail.Ends M (M.initCfg (input p q x)) T [g x] :=
    (H x).runFrom_of_le le_rfl
  have hx : Trail.Face (cut d r) true (input p q x) (input p q (x.1,y.2)) :=
    Trail.from_left (by simp only [input,word_length]) (by simp only [input,take])
  have hy : Trail.Face (cut d r) false (input p q y) (input p q (x.1,y.2)) :=
    Trail.from_right (by simp only [input,word_length]) (by simp only [input,drop])
  have hu := hs y
  rw [← hg] at hu
  obtain ⟨ho,hc⟩ := Trail.rectangular (inside d r).1 hx hy (hs x) hu htr (hs _)
  exact (H.equal _ _ _).mpr ⟨(List.cons.inj ho).1,hc⟩

theorem Panel.moves (z : Point d) :
    ∑ r : Mark p q, (H.stamp r z).2.length ≤ T := by
  have hu := sum_crossingCount_le_moveStepCount M (input p q z) T
    (univ.image (@cut p q d))
  rw [sum_image (cut_inj d).injOn] at hu
  simpa only [stamp,live,List.length_map,crossingCount] using hu.trans
    (moveStepCount_le _ _ _)

end Parity

end QGCT.Catalog.Split
