module

public import QGCT.Quantum.ConeBoundary
public import QGCT.Quantum.ChainCapacity

/-!
# A two-way cut with unary responses

Bob owns the query inputs. He also owns each gate that has a query in
its cone and whose every argument cone meets the query set. Thus Alice
can keep arbitrarily long paths of gates that each have a query-free
argument. Each of her outputs depends on at most one incoming Bob wire.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Backbone QGCT.Quantum.Components

namespace QGCT.Quantum.Cone.Duplex

variable {n m : ℕ} (C : Circuit signature n 1) (Q : Finset (Fin n))

def remoteGate (g : Fin C.size) : Prop :=
  ¬ Disjoint (inputs C (.gate g)) Q ∧ ∀ w ∈ args C g, ¬ Disjoint (inputs C w) Q

def split : DAGCut C Qᶜ := by
  classical
  exact ⟨fun g => decide (¬remoteGate C Q g)⟩

lemma local_iff (g : Fin C.size) :
    (split C Q).alice g = true ↔ ¬remoteGate C Q g := by
  classical
  simp [split]

lemma remote_iff (g : Fin C.size) :
    (split C Q).alice g ≠ true ↔ remoteGate C Q g := by
  simp [local_iff]

private lemma single_port (w : Wire n C.size) :
    ((split C Q).remotePort w).card ≤ 1 := by
  rw [DAGCut.remotePort]
  split <;> simp

lemma clean (w : Wire n C.size) (h : Disjoint (inputs C w) Q) :
    (split C Q).feedback w = ∅ := by
  cases w with
  | input i =>
    rw [inputs,disjoint_singleton_left] at h
    rw [DAGCut.feedback,ite_eq_left (show (split C Q).owner (.input i) = true by
      simp [DAGCut.owner,Wire.elim,h])]
  | gate g =>
    have hg := (local_iff C Q g).mpr (fun e => e.1 h)
    rw [DAGCut.feedback,ite_eq_left hg]
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hb
    rw [clean ((C.program.lines g).wires a)
      (disjoint_of_subset_left (inputs_mono C ⟨g,a⟩) h)] at ha
    exact notMem_empty _ ha
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

/-- Each incoming message used by a local output lies in the feedback
of its sole possibly active argument. This does not bound the total
number of feedback ports, the fanout, or the length of the path. -/
theorem unary (w : Wire n C.size) : ((split C Q).feedback w).card ≤ 1 := by
  cases w with
  | input i =>
    rw [DAGCut.feedback]
    split
    · simp
    · exact single_port _ _ _
  | gate g =>
    by_cases hd : Disjoint (inputs C (.gate g)) Q
    · rw [clean C Q _ hd]
      simp
    by_cases hg : (split C Q).alice g = true
    swap
    · rw [DAGCut.feedback,ite_eq_right hg]
      exact single_port _ _ _
    have hv : ∃ v ∈ args C g, Disjoint (inputs C v) Q := by
      by_contra! hf
      exact (local_iff C Q _).mp hg ⟨hd,hf⟩
    obtain ⟨v,hv,hfree⟩ := hv
    have hone : ((args C g).erase v).card ≤ 1 := by
      rw [card_erase_of_mem hv]
      have := card_args C g
      omega
    rw [DAGCut.feedback,ite_eq_left hg]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    have he (r) (u) (hu : u ∈ (split C Q).feedback ((C.program.lines g).wires r)) :
        (C.program.lines g).wires r ∈ (args C g).erase v := by
      refine mem_erase.mpr ⟨?_,slot_in (C := C) ⟨g,r⟩⟩
      intro eq
      rw [eq,clean C Q _ hfree] at hu
      exact notMem_empty _ hu
    have hij := card_le_one.mp hone _ (he i _ hi) _ (he j _ hj)
    rw [← hij] at hj
    exact card_le_one.mp (unary ((C.program.lines g).wires i)) _ hi _ hj
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl i

def crossings : Finset C.Slot :=
  univ.filter fun p => (split C Q).owner (C.slotWire p) = true ∧ (split C Q).alice p.1 ≠ true

lemma ports_le : ((split C Q).ports true).card ≤ (crossings C Q).card + 1 := by
  have hs : (split C Q).ports true ⊆ insert (C.outputs 0) ((crossings C Q).image C.slotWire) := by
    intro w hw
    obtain ⟨ho,⟨_,he⟩ | ⟨g,hg,a,rfl⟩⟩ := (mem_filter.mp hw).2
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_image.mpr ⟨⟨g,a⟩,mem_filter.mpr ⟨mem_univ _,ho,hg⟩,rfl⟩)
  exact (card_le_card hs).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))

variable {C : Circuit signature (m*m) 1}

/-- Unary response tables have two entries. Count each source only once,
even when the query side reads it many times. -/
theorem demand (hm : 4 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ρ : Perm (Fin m)) (Z : Finset (Fin (m*m))) :
    (forward m 0).card ≤ 2*((crossings C (pull ρ (controls m) ∪ Z)).card + 1) + Z.card := by
  let Q := pull ρ (controls m) ∪ Z
  have hd : Disjoint Qᶜ (pull ρ (controls m)) :=
    disjoint_of_subset_right subset_union_left disjoint_compl_left
  have hs : pull ρ (forward m 0) \ Z ⊆ Qᶜ ∩ pull ρ (forward m 0) := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨mem_compl.mpr (notMem_union.mpr ⟨fun h =>
      disjoint_left.mp (controls_disjoint m) (mem_pull.mp hi) (mem_pull.mp h),hn⟩),hi⟩
  obtain ⟨x,y,h⟩ := (forward_relabel hm ρ hd).restrict
  have ha := ((split C Q).index_le hc x y h).trans
    ((split C Q).tableBits_le (r := 1) (fun w _ => unary C Q w))
  rw [Fintype.card_coe,pow_one] at ha
  have hb := (card_le_card hs).trans ha
  have ht := le_card_sdiff Z (pull ρ (forward m 0))
  rw [card_pull] at ht
  have := ports_le C Q
  change _ ≤ 2*((crossings C Q).card + 1) + _
  omega

end QGCT.Quantum.Cone.Duplex
