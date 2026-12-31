module

public import QGCT.Quantum.ForwardMessages
public import QGCT.Quantum.GateBranches

/-!
# One-way cuts induced by input dependencies

An input belongs to the support of a wire if it can reach that wire
in the graph. This is a syntactic support. Assign to Alice precisely
the wires whose supports miss the query set. There is no feedback.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Backbone

namespace QGCT.Quantum.Cone

variable {n m : ℕ} (C : Circuit signature n 1)

def inputs : Wire n C.size → Finset (Fin n)
  | .input i => {i}
  | .gate g => univ.biUnion fun a => inputs ((C.program.lines g).wires a)
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq g rfl a

lemma inputs_mono (p : C.Slot) : inputs C (C.slotWire p) ⊆ inputs C (.gate p.1) := by
  intro i hi
  rw [inputs]
  exact mem_biUnion.mpr ⟨p.2,mem_univ _,hi⟩

/-- A nullary constant has no input ancestors. Use one as the
denominator floor in the growth comparison. -/
def span (w : Wire n C.size) : ℕ := max 1 (inputs C w).card

def cut (Q : Finset (Fin n)) : DAGCut C Qᶜ :=
  ⟨fun g => decide (Disjoint (inputs C (.gate g)) Q)⟩

lemma alice (w : Wire n C.size) (Q : Finset (Fin n)) :
    (cut C Q).owner w = true ↔ Disjoint (inputs C w) Q := by
  cases w with
  | input i => simp [DAGCut.owner,Wire.elim,inputs]
  | gate g => simp [DAGCut.owner,Wire.elim,cut]

lemma no_feedback (Q : Finset (Fin n)) : (cut C Q).ports false = ∅ := by
  apply eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨ho,h | ⟨g,hg,a,rfl⟩⟩ := (mem_filter.mp hw).2
  · exact Bool.false_ne_true h.1
  have ht : (cut C Q).owner (.gate g) = true := Bool.eq_true_of_not_eq_false hg
  have h := disjoint_of_subset_left (inputs_mono C ⟨g,a⟩) ((alice C _ Q).mp ht)
  have he := (alice C _ _).mpr h
  exact Bool.false_ne_true (ho.symm.trans he)

def boundary (Q : Finset (Fin n)) : Finset C.Slot :=
  univ.filter fun p => Disjoint (inputs C (C.slotWire p)) Q ∧
    ¬ Disjoint (inputs C (.gate p.1)) Q

lemma ports_le (Q : Finset (Fin n)) : ((cut C Q).ports true).card ≤ (boundary C Q).card + 1 := by
  have hs : (cut C Q).ports true ⊆ insert (C.outputs 0) ((boundary C Q).image C.slotWire) := by
    intro w hw
    obtain ⟨ho,⟨_,he⟩ | ⟨g,hg,a,rfl⟩⟩ := (mem_filter.mp hw).2
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert_of_mem (mem_image.mpr ⟨⟨g,a⟩,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩)
    · exact (alice C _ _).mp ho
    · exact fun h => hg ((alice C _ _).mpr h)
  exact (card_le_card hs).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))

variable {C : Circuit signature (m*m) 1}

/-- A constraint simultaneously valid for every order of vertices and
every extra set of coordinates moved to the query side. -/
theorem hamiltonian_boundary (hm : 4 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ρ : Perm (Fin m)) (Z : Finset (Fin (m*m))) :
    (forward m 0).card ≤ (boundary C (pull ρ (controls m) ∪ Z)).card + 1 + Z.card := by
  let Q := pull ρ (controls m) ∪ Z
  have hd : Disjoint Qᶜ (pull ρ (controls m)) :=
    disjoint_of_subset_right subset_union_left disjoint_compl_left
  have hs : pull ρ (forward m 0) \ Z ⊆ Qᶜ ∩ pull ρ (forward m 0) := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨mem_compl.mpr (notMem_union.mpr ⟨fun h =>
      disjoint_left.mp (controls_disjoint m) (mem_pull.mp hi) (mem_pull.mp h),hn⟩),hi⟩
  have hd' := ((card_le_card hs).trans ((cut C Q).forward_ports hc hm ρ hd
    (no_feedback C Q))).trans (ports_le C Q)
  have h := le_card_sdiff Z (pull ρ (forward m 0))
  rw [card_pull] at h
  change _ ≤ (boundary C Q).card + 1 + _
  omega

end QGCT.Quantum.Cone
