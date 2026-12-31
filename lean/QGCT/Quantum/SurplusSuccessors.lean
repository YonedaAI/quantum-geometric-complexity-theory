module

public import QGCT.Quantum.SurplusPair

/-!
# Private predecessors and the operation at the next gate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

lemma Frame.seed_opposite (f : Frame A) (a : Stem A i) (eg : Reads C i g)
    (e : Feeds C g h) (hc : Safe A 1 (.gate h)) : bit C g ≠ bit C h := by
  intro he
  obtain ⟨r,ne,er⟩ := a.other g
  have og := a.open1 eg
  have oh := a.open2 eg e
  obtain ⟨k,ek⟩ := oh.next f.normal
  have hh := ((Fixed.first C i i (bit C g)).force og.binary eg rfl).force oh.binary e he
  rcases f.seed_triple a eg er ne e (hh.ready (hc.gate ek) ek) with h | h | h
  · exact ((before e).trans (before ek)).ne h.symm
  · subst k
    exact blocked f.normal og.binary (a.open1 er).binary oh.binary eg er
      (f.seed_different a eg er ne e hc) e ek
  exact (before ek).ne h.symm

lemma Frame.seed_no_private (f : Frame A) (a : Stem A i) (eg : Reads C i g)
    (e : Feeds C k g) (hs : Sole C k g) (ok : OpenGate A k) : False := by
  obtain ⟨r,ne,er⟩ := a.other g
  have og := a.open1 eg
  have or' := a.open1 er
  obtain ⟨h,eh⟩ := og.next f.normal
  have oh := a.open2 eg eh
  have hk := ok.outside
  have hr : r ≠ h := fun he => f.seed_no_direct a eg eh (he ▸ er)
  have hkr : k ≠ r := fun he => f.seed_no_direct a (he.symm ▸ er) e eg
  have hkg := (before e).ne
  have hgh := (before eh).ne
  have hkh := ((before e).trans (before eh)).ne
  have hx := Fixed.first C i i (bit C g)
  have hg := hx.force og.binary eg rfl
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
      · exact hx.saved eg
      · exact hx.saved er
      exact hg.saved eh⟩
  refine f.limit_single p (by simp [p,Capped,Gain.labels]) rfl ?_ ?_
  · change Disjoint T (spent A)
    simpa [T,disjoint_insert_left] using And.intro hk
      (And.intro og.outside (And.intro or'.outside oh.outside))
  change Disjoint ({i,i} : Finset (Fin n)) (used A)
  simpa using a.free

lemma Frame.seed_no_common (f : Frame A) (a : Stem A i)
    (eg : Reads C i g) (er : Reads C i r) (ne : g ≠ r)
    (e : Feeds C g h) (e' : Feeds C r h)
    (hc : Safe A 1 (.gate h)) : False :=
  opposite_exits f.normal (a.open1 eg).binary (a.open1 er).binary (a.open2 eg e).binary
    eg er (f.seed_different a eg er ne e hc) e e'

lemma Frame.seed_no_return (f : Frame A) (a : Stem A i)
    (eg : Reads C i g) (er : Reads C i r) (e : Feeds C g h) (e' : Feeds C h r)
    (hc : Safe A 1 (.gate h)) : False :=
  blocked f.normal (a.open1 eg).binary (a.open1 er).binary (a.open2 eg e).binary
    eg er (f.seed_different a eg er ((before e).trans (before e')).ne e hc) e e'

lemma Frame.opposite (f : Frame A) (a : Label A i) (eg : Reads C i g)
    (e : Feeds C g h) : bit C g ≠ bit C h :=
  f.seed_opposite a.stem eg e ((a.safe.tail eg).tail e)

lemma Frame.no_private (f : Frame A) (a : Label A i) (eg : Reads C i g)
    (e : Feeds C k g) (hs : Sole C k g) (ok : OpenGate A k) : False :=
  f.seed_no_private a.stem eg e hs ok

lemma Frame.no_common (f : Frame A) (a : Label A i)
    (eg : Reads C i g) (er : Reads C i r) (ne : g ≠ r)
    (e : Feeds C g h) (e' : Feeds C r h) : False :=
  f.seed_no_common a.stem eg er ne e e' ((a.safe.tail eg).tail e)

lemma Frame.no_return (f : Frame A) (a : Label A i)
    (eg : Reads C i g) (er : Reads C i r) (e : Feeds C g h) (e' : Feeds C h r) : False :=
  f.seed_no_return a.stem eg er e e' ((a.safe.tail eg).tail e)

end QGCT.Quantum.Surplus
