module

public import QGCT.Quantum.DuplexSelectors
public import QGCT.Quantum.ConeDemand

/-!
# Multiscale growth only on conditionally informative slots

A slot counts only if its source is actually read at a cut and can
give a different answer from a second data row with identical earlier
visible transcripts on every address. The condition is semantic, and
can fail even for wires depending syntactically on every coordinate.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Backbone

namespace QGCT.Quantum.Cone.Duplex

variable {m K : ℕ} {C : Circuit signature (m*m) 1}

abbrev Cuts (C : Circuit signature (m*m) 1) :=
  (Q : Finset (Fin (m*m))) → DAGCut C Qᶜ

variable (P : Cuts C)

def edges (Q : Finset (Fin (m*m))) : Finset C.Slot :=
  univ.filter fun p => (P Q).owner (C.slotWire p) = true ∧ (P Q).alice p.1 ≠ true

def informative (p : C.Slot) : Prop :=
  ∃ (ρ : Perm (Fin m)) (Z : Finset (Fin (m*m))) (Y : Selectors ρ Z)
    (d : Row ρ Z) (w : ↥((P (marked ρ Z)).ports true)),
    p ∈ edges P (marked ρ Z) ∧ C.slotWire p = w.val ∧
      w ∈ (P (marked ρ Z)).ambiguous interpretation (data ρ Z) Y.query d

def eligible : Finset C.Slot := by
  classical
  exact univ.filter (informative P)

lemma mem_eligible (p : C.Slot) : p ∈ eligible P ↔ informative P p := by
  classical
  simp [eligible]

/-- In particular, a saturated disjunction contributes nothing, even
when the wire directly reads a new variable with high fanout. -/
theorem excludes_disjunction {p : C.Slot}
    (h : ∀ z, C.program.trace interpretation z (C.slotWire p) = anyBit (m*m) z) :
    p ∉ eligible P := by
  intro hp
  obtain ⟨ρ,Z,Y,d,w,_,hw,ha⟩ := (mem_eligible P p).mp hp
  obtain ⟨e,j,_,hne⟩ := ((P _).mem_ambiguous _ _ _ _ _).mp ha
  apply hne
  unfold DAGCut.sent
  rw [← hw,h,h,Y.filled,Y.filled]

/-- Every unary cut family must meet the full table demand on slots
carrying conditionally varying messages. -/
theorem information_demand (hu : ∀ Q w, ((P Q).feedback w).card ≤ 1) (hm : 4 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    Demand.Holds (edges P) (eligible P) := by
  intro ρ Z
  let Q := marked ρ Z
  obtain ⟨Y⟩ := selectors_exist ρ Z hm
  obtain ⟨d,hd⟩ := (P Q).ambiguity_row interpretation (data ρ Z) Y.query hc Y.reads
    (b := 1) (fun w _ => hu Q w)
  rw [Fintype.card_coe,pow_one] at hd
  let A := (P Q).ambiguous interpretation (data ρ Z) Y.query d
  let E := eligible P ∩ edges P Q
  have hs : A.image Subtype.val ⊆ insert (C.outputs 0) (E.image C.slotWire) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨ho,⟨_,he⟩ | ⟨g,hg,a,ha⟩⟩ := (mem_filter.mp w.property).2
    · exact mem_insert.mpr (Or.inl he)
    let p : C.Slot := ⟨g,a⟩
    have hp : C.slotWire p = w.val := ha
    have hr : p ∈ edges P Q := mem_filter.mpr ⟨mem_univ _,hp.symm ▸ ho,hg⟩
    have he : p ∈ eligible P := (mem_eligible P p).mpr ⟨ρ,Z,Y,d,w,hr,hp,hw⟩
    exact mem_insert_of_mem (mem_image.mpr ⟨p,mem_inter.mpr ⟨he,hr⟩,hp⟩)
  have ht := (card_le_card hs).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  rw [card_image_of_injective _ Subtype.val_injective] at ht
  exact (table_size ρ Z).trans (Nat.add_le_add_right (hd.trans (Nat.mul_le_mul_left _ ht)) _)

theorem informative_multiscale (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (d : C.Slot → ℕ) (hd : ∀ p ∈ eligible (split C),
      side C (.gate p.1) ≤ side C (C.slotWire p)*2^(d p)) :
    K*(m*m) ≤ 16 * ∑ p ∈ eligible (split C), (d p + 10) := by
  apply Demand.scales hm (information_demand (split C) (unary C) (by omega) hc)
  intro p hp
  push_cast
  exact charge_scales C (by omega) hk p (hd p hp)

/-- All slots outside the conditioned set may have arbitrarily large
growth. Neither fanout nor total cone size is bounded. -/
theorem informative_growth (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {d : ℕ} (hd : ∀ p ∈ eligible (split C),
      side C (.gate p.1) ≤ side C (C.slotWire p)*2^d) :
    K*(m*m) ≤ 32*(d+10)*C.size := by
  have h := informative_multiscale hm hk hc (fun _ => d) hd
  rw [sum_const,smul_eq_mul] at h
  have hs := (card_le_univ (eligible (split C))).trans (slots_le C)
  linarith only [h,Nat.mul_le_mul_right (d+10) hs]

end QGCT.Quantum.Cone.Duplex
