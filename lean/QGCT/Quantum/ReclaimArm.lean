module

public import QGCT.Quantum.SurplusPair

/-!
# A regular reader with a possibly obstructed companion

Only the chosen reader needs open successors. Every reader of its
input must itself be open. This suffices for the single-pin argument,
including the exclusion of a private predecessor.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Reclaim

variable {n : ℕ} {C : Circuit signature n 1} {E X : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h k r s t : Fin C.size} {b : Bool}


structure Arm (A : Finset (Gain C E)) (i : Fin n) (g : Fin C.size) : Prop extends Frame A where
  mem : i ∈ E
  free : i ∉ used A
  reads : Reads C i g
  another : ∃ r, g ≠ r ∧ Reads C i r
  open1 : ∀ {h}, Reads C i h → OpenGate A h
  clear : Safe A 1 (.gate g)

namespace Arm

lemma of_stem (f : Frame A) (u : Stem A i) (e : Reads C i g) : Arm A i g :=
  ⟨f,u.mem,u.free,e,u.other g,fun {_} => u.open1,u.safe.tail e⟩

variable (a : Arm A i g)
include a

lemma no_direct (eg : Reads C i k) (e : Feeds C k h) : ¬ Reads C i h :=
  fun eh => fork a.normal (a.open1 eg).binary (a.open1 eh).binary eg eh e

lemma triple (er : Reads C i r) (ne : g ≠ r) (e : Feeds C g h)
    (ht : t ∈ ready A i i (bit C g)) : t = g ∨ t = r ∨ t = h := by
  have hx := Fixed.first C i i (bit C g)
  have hg := a.open1 a.reads
  exact a.tight_at a.mem a.free (hx.ready hg a.reads) (hx.ready (a.open1 er) er)
    ((hx.force hg.binary a.reads rfl).ready (a.clear.gate e) e)
    ne (before e).ne (fun h => a.no_direct a.reads e (h ▸ er)) ht

lemma pair (er : Reads C i r) (ne : g ≠ r) (et : Reads C i t) : t = g ∨ t = r := by
  obtain ⟨h,e⟩ := (a.open1 a.reads).next a.normal
  rcases a.triple er ne e ((Fixed.first _ _ _ _).ready (a.open1 et) et) with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  exact (a.no_direct a.reads e (h ▸ et)).elim

lemma unique (e : Feeds C g h) : Sole C g h := by
  obtain ⟨r,ne,er⟩ := a.another
  intro t et
  have hx := Fixed.first C i i (bit C g)
  rcases a.triple er ne e
      ((hx.force (a.open1 a.reads).binary a.reads rfl).ready (a.clear.gate et) et) with h|h|h
  · exact ((before et).ne h.symm).elim
  · exact (a.no_direct a.reads et (h.symm ▸ er)).elim
  exact h

lemma no_private (e : Feeds C k g) (hs : Sole C k g) (ok : OpenGate A k) : False := by
  obtain ⟨r,ne,er⟩ := a.another
  have og := a.open1 a.reads
  have or' := a.open1 er
  obtain ⟨h,eh⟩ := og.next a.normal
  have oh := a.clear.gate eh
  have hk := ok.outside
  have hr : r ≠ h := fun he => a.no_direct a.reads eh (he ▸ er)
  have hkr : k ≠ r := fun he => a.no_direct (he.symm ▸ er) e a.reads
  have hkg := (before e).ne
  have hgh := (before eh).ne
  have hkh := ((before e).trans (before eh)).ne
  have hx := Fixed.first C i i (bit C g)
  have hg := hx.force og.binary a.reads rfl
  let T : Finset (Fin C.size) := {k,g,r,h}
  have ht : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (by simp [hkg,hkr,hkh]),
      card_insert_of_notMem (by simp [ne,hgh]),card_pair hr]
  let p : Gain C E := ⟨i,i,bit C g,T,{k},a.mem,a.mem,by simp [ht],
    by simpa using ok.out,by
      intro l hl t et
      rw [mem_singleton.mp hl] at et
      rw [hs t et]
      exact ⟨_,hg⟩,by
      intro l hl hn
      simp only [T,mem_insert,mem_singleton] at hl hn
      rcases hl with rfl | rfl | rfl | rfl
      · exact (hn rfl).elim
      · exact hx.saved a.reads
      · exact hx.saved er
      exact hg.saved eh⟩
  refine a.limit_single p (by simp [p,Capped,Gain.labels]) rfl ?_ ?_
  · change Disjoint T (spent A)
    simpa [T,disjoint_insert_left] using And.intro hk
      (And.intro og.outside (And.intro or'.outside oh.outside))
  change Disjoint ({i,i} : Finset (Fin n)) (used A)
  simpa using a.free

end Arm

end QGCT.Quantum.Reclaim
