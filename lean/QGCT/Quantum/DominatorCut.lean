module

public import QGCT.Quantum.DominatorSupport
public import QGCT.Quantum.DuplexInformation

/-!
# A two-way cut allowing shared subcomputations to reconverge

Alice owns a wire whenever deleting at most one earlier wire disconnects
it from every query input. This includes arbitrary networks downstream
of a common query bottleneck. Every such network still needs at most one
incoming feedback bit at each outgoing port.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Cone.Dominator

variable {n : ℕ} (C : Circuit signature n 1) (Q : Finset (Fin n))

def localWire (w : Wire n C.size) : Prop :=
  ∃ A ∈ groups C w, Disjoint (inputs C w \ A) Q

def split : DAGCut C Qᶜ := by
  classical
  exact ⟨fun g => decide (localWire C Q (.gate g))⟩

lemma owner (w : Wire n C.size) : (split C Q).owner w = true ↔ localWire C Q w := by
  classical
  cases w with
  | gate g => simp [DAGCut.owner,Wire.elim,split]
  | input i => simp [localWire,mem_groups,DAGCut.owner,Wire.elim,inputs]

lemma local_clean (w : Wire n C.size) (h : Disjoint (inputs C w) Q) :
    (split C Q).owner w = true := by
  apply (owner C Q w).mpr
  exact ⟨∅,mem_insert_self _ _,by simpa⟩

lemma local_through (v w : Wire n C.size) (hne : w ≠ v)
    (h : Disjoint (residual C v w) Q) : (split C Q).owner w = true := by
  by_cases hd : Disjoint (inputs C w) Q
  · exact local_clean C Q w hd
  obtain ⟨i,hi,ha⟩ := not_disjoint_iff.mp hd
  have he := (lost C v w i hi (disjoint_right.mp h ha)).2.resolve_left hne
  apply (owner C Q w).mpr
  exact ⟨exclusive C w v,(mem_groups _ _ _).mpr (Or.inr ⟨v,he,rfl⟩),by rwa [remaining]⟩

lemma clean (w : Wire n C.size) (h : Disjoint (inputs C w) Q) :
    (split C Q).feedback w = ∅ := by
  have ho := local_clean C Q w h
  cases w with
  | input i => rw [DAGCut.feedback,ite_eq_left ho]
  | gate g =>
    have hg : (split C Q).alice g = true := ho
    rw [DAGCut.feedback,ite_eq_left hg]
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hu
    rw [clean ((C.program.lines g).wires a)
      (disjoint_of_subset_left (inputs_mono C ⟨g,a⟩) h)] at ha
    exact notMem_empty _ ha
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

/-- If every active path from w passes through v, all the feedback
needed at w is already present at v. The two arguments of w can both
be active and share v by arbitrarily many paths. -/
theorem through (v w : Wire n C.size) (h : Disjoint (residual C v w) Q) :
    (split C Q).feedback w ⊆ (split C Q).feedback v := by
  by_cases he : w = v
  · rw [he]
  have ho := local_through C Q v w he h
  cases w with
  | input i =>
    rw [DAGCut.feedback,ite_eq_left ho]
    exact empty_subset _
  | gate g =>
    have hg : (split C Q).alice g = true := ho
    rw [DAGCut.feedback,ite_eq_left hg]
    intro u hu
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hu
    exact through v ((C.program.lines g).wires a)
      (disjoint_of_subset_left (residual_mono C v ⟨g,a⟩ he) h) ha
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

theorem unary (w : Wire n C.size) : ((split C Q).feedback w).card ≤ 1 := by
  by_cases ho : (split C Q).owner w = true
  · obtain ⟨A,hA,hd⟩ := (owner C Q w).mp ho
    rcases (mem_groups C w A).mp hA with rfl | ⟨v,hv,rfl⟩
    · rw [sdiff_empty] at hd
      rw [clean C Q w hd]
      simp
    rw [remaining] at hd
    exact (card_le_card (through C Q v w hd)).trans (unary v)
  have h : (split C Q).feedback w = (split C Q).remotePort w := by
    cases w with
    | input i => rw [DAGCut.feedback,ite_eq_right ho]
    | gate g =>
      change (split C Q).alice g ≠ true at ho
      rw [DAGCut.feedback,ite_eq_right ho]
  rw [h,DAGCut.remotePort]
  split <;> simp
termination_by w.rank
decreasing_by exact hv

end QGCT.Quantum.Cone.Dominator
