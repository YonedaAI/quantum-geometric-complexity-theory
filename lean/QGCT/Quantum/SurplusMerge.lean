module

public import QGCT.Quantum.SurplusDisjoint

/-!
# A gate merging two readers has a single successor
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

open Classical in
def direct (A : Finset (Gain C E)) : Finset (Fin C.size) :=
  univ.filter (fun g => ∃ i, Label A i ∧ Reads C i g)

@[simp] lemma mem_direct : g ∈ direct A ↔ ∃ i, Label A i ∧ Reads C i g := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma Frame.after (f : Frame A) (hg : g ∈ direct A) (e : Feeds C g h) :
    h ∉ direct A := by
  intro hh
  obtain ⟨i,a,eg⟩ := mem_direct.mp hg
  obtain ⟨j,d,dh⟩ := mem_direct.mp hh
  exact f.no_private d dh e (f.sole a eg e) (a.open1 eg)

structure CoreMerge (A : Finset (Gain C E)) (i j : Fin n) (g s h : Fin C.size) :
    Prop extends Frame A where
  a : Stem A i
  d : Stem A j
  eg : Reads C i g
  ds : Reads C j s
  ne : g ≠ s
  gh : Feeds C g h
  sh : Feeds C s h
  clear : Safe A 1 (.gate h)
  distinct : ∀ r, Reads C i r → Reads C j r → i = j

namespace CoreMerge

variable (u : CoreMerge A i j g s h)
include u

lemma swap : CoreMerge A j i s g h := ⟨u.toFrame,u.d,u.a,u.ds,u.eg,u.ne.symm,u.sh,u.gh,
  u.clear,fun r hi hj => (u.distinct r hj hi).symm⟩

lemma ij : i ≠ j := fun e => u.seed_no_common u.a u.eg (e.symm ▸ u.ds) u.ne u.gh u.sh u.clear

lemma disjoint (er : Reads C i r) (dp : Reads C j p) : r ≠ p :=
  fun e => u.ij (u.distinct _ er (e.symm ▸ dp))

lemma h_clear (er : Reads C i r) : h ≠ r :=
  fun e => u.seed_no_direct u.a u.eg u.gh (e.symm ▸ er)

lemma k_clear (e : Feeds C h k) (er : Reads C i r) : k ≠ r :=
  fun h => u.seed_no_return u.a u.eg er u.gh (h ▸ e) u.clear

lemma open_h : OpenGate A h := u.a.open2 u.eg u.gh

lemma same : bit C g = bit C s := by
  exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _
    (u.seed_opposite u.a u.eg u.gh u.clear) (u.seed_opposite u.d u.ds u.sh u.clear)

lemma fixed_h : Fixed C i j (bit C g) (.gate h) (bit C g) := by
  have hg := (Fixed.first C i j (bit C g)).force (u.a.open1 u.eg).binary u.eg rfl
  have hs := (Fixed.second C i j (bit C g)).force (u.d.open1 u.ds).binary u.ds u.same
  exact hg.both hs (u.open_h.binary.both u.gh u.sh (fun e => u.ne (Wire.gate.inj e)))

lemma price_merge : (ready A i j (bit C g)).card ≤ 6 := by
  have hg := (Fixed.first C i j (bit C g)).force (u.a.open1 u.eg).binary u.eg rfl
  have hs := (Fixed.second C i j (bit C g)).force (u.d.open1 u.ds).binary u.ds u.same
  exact u.price_pair u.a u.d (hg.ready u.open_h u.gh) (BothFixed.of_pair u.open_h.binary
    (u.open_h.binary.both u.gh u.sh (fun e => u.ne (Wire.gate.inj e))) hg hs)

theorem unique (e : Feeds C h k) : Sole C h k := by
  obtain ⟨r,hr,er⟩ := u.a.other g
  obtain ⟨q,hq,dq⟩ := u.d.other s
  have hx := Fixed.first C i j (bit C g)
  have hy := Fixed.second C i j (bit C g)
  have ht : ({k,h,g,r,s,q} : Finset (Fin C.size)) ⊆ ready A i j (bit C g) :=
    insert_subset (u.fixed_h.ready (u.clear.gate e) e) <|
    insert_subset ((hx.force (u.a.open1 u.eg).binary u.eg rfl).ready u.open_h u.gh) <|
    insert_subset (hx.ready (u.a.open1 u.eg) u.eg) <|
    insert_subset (hx.ready (u.a.open1 er) er) <|
    insert_subset (hy.ready (u.d.open1 u.ds) u.ds) <|
    singleton_subset_iff.mpr (hy.ready (u.d.open1 dq) dq)
  have he := eq_of_subset_of_card_le ht (u.price_merge.trans (by
    rw [card_insert_of_notMem (by simp [(before e).ne.symm,u.k_clear e u.eg,
          u.k_clear e er,u.swap.k_clear e u.ds,u.swap.k_clear e dq]),
      card_insert_of_notMem (by simp [u.h_clear u.eg,u.h_clear er,
          u.swap.h_clear u.ds,u.swap.h_clear dq]),
      card_insert_of_notMem (by simp [hr,u.ne,u.disjoint u.eg dq]),
      card_insert_of_notMem (by simp [u.disjoint er u.ds,u.disjoint er dq]),
      card_pair hq]))
  intro t et
  have hh := u.fixed_h.ready (u.clear.gate et) et
  rw [← he] at hh
  simpa [(before et).ne.symm,u.k_clear et u.eg,u.k_clear et er,
    u.swap.k_clear et u.ds,u.swap.k_clear et dq] using hh

end CoreMerge

structure Merge (A : Finset (Gain C E)) (i j : Fin n) (g s h : Fin C.size) :
    Prop extends Rigid A where
  a : Label A i
  d : Label A j
  eg : Reads C i g
  ds : Reads C j s
  ne : g ≠ s
  gh : Feeds C g h
  sh : Feeds C s h

namespace Merge

variable (u : Merge A i j g s h)
include u

lemma swap : Merge A j i s g h := ⟨u.toRigid,u.d,u.a,u.ds,u.eg,u.ne.symm,u.sh,u.gh⟩

lemma core : CoreMerge A i j g s h :=
  ⟨u.toFrame,u.a.stem,u.d.stem,u.eg,u.ds,u.ne,u.gh,u.sh,(u.a.safe.tail u.eg).tail u.gh,
   fun _ => u.unique_reader u.a u.d⟩

lemma ij : i ≠ j :=
  u.core.ij

lemma disjoint (er : Reads C i r) (dp : Reads C j p) : r ≠ p :=
  u.core.disjoint er dp

lemma h_clear (er : Reads C i r) : h ≠ r :=
  u.core.h_clear er

lemma k_clear (e : Feeds C h k) (er : Reads C i r) : k ≠ r :=
  u.core.k_clear e er

lemma open_h : OpenGate A h :=
  u.core.open_h

lemma same : bit C g = bit C s :=
  u.core.same

lemma fixed_h : Fixed C i j (bit C g) (.gate h) (bit C g) :=
  u.core.fixed_h

theorem unique (e : Feeds C h k) : Sole C h k := u.core.unique e

end Merge

end QGCT.Quantum.Surplus
