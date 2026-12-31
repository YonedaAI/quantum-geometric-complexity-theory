module

public import QGCT.Quantum.PivotAssignment

/-!
# A selected pivot excludes at most two rivals

Each gate argument can represent only one variable, either directly
or through an assigned pivot. A triple can therefore conflict with
at most one rival per gate. At the earliest pivot a collision must
be a direct raw read. It is already charged to a second joint reader.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Triples.Assigned

variable {n : ℕ} {C : Circuit signature n 1} {i j k : Fin n} {g : Fin C.size}
  {w : Wire n C.size}

def stands (C : Circuit signature n 1) (w : Wire n C.size) (i : Fin n) : Prop :=
  w = .input i ∨ ∃ T : Assigned C i, w = .gate T.gate

lemma stands_unique (hi : stands C w i) (hj : stands C w j) : i = j := by
  rcases hi with hi | ⟨T,hi⟩ <;> rcases hj with hj | ⟨U,hj⟩
  · exact Wire.input.inj (hi.symm.trans hj)
  · exact (by cases hi.symm.trans hj)
  · exact (by cases hi.symm.trans hj)
  · exact T.unique U (Wire.gate.inj (hi.symm.trans hj))

variable (T : Assigned C i)

lemma owned (hg : g ∈ T.set) : ∃ a ∈ args C g, stands C a i := by
  rcases T.role g hg with h | h
  · exact ⟨_,h,Or.inl rfl⟩
  exact ⟨_,h,Or.inr ⟨T,rfl⟩⟩

def rivals (g : Fin C.size) : Finset (Fin n) := by
  classical
  exact univ.filter fun j => j ≠ i ∧ ∃ a ∈ args C g, stands C a j

def conflicts := insert i ((T.set.erase T.gate).biUnion (rivals (C := C) (i := i)))

lemma mem_rivals : j ∈ rivals (C := C) (i := i) g ↔
    j ≠ i ∧ ∃ a ∈ args C g, stands C a j := by
  classical
  simp only [rivals,mem_filter,mem_univ,true_and]

lemma single_rival (hg : g ∈ T.set) : (rivals (C := C) (i := i) g).card ≤ 1 := by
  obtain ⟨a,ha,hown⟩ := T.owned hg
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨hji,b,hb,hj⟩ := mem_rivals.mp hj
  obtain ⟨hki,c,hc,hk⟩ := mem_rivals.mp hk
  have hba : b ≠ a := fun he => hji (stands_unique (he ▸ hj) hown)
  have hca : c ≠ a := fun he => hki (stands_unique (he ▸ hk) hown)
  obtain rfl := arg_unique ha hb hc hba hca
  exact stands_unique hj hk

lemma conflicts_card : T.conflicts.card ≤ 3 := by
  apply (card_insert_le _ _).trans
  have h := sum_le_card_nsmul (T.set.erase T.gate)
    (fun g => (rivals (C := C) (i := i) g).card) 1
    (fun _ hg => T.single_rival (mem_erase.mp hg).2)
  rw [smul_eq_mul,mul_one,card_erase_of_mem T.main,T.triple.1] at h
  exact Nat.add_le_add_right (card_biUnion_le.trans h) _

lemma collide (U : Assigned C j) (hle : T.gate ≤ U.gate)
    (hg : g ∈ T.set) (hu : g ∈ U.set) : j ∈ T.conflicts := by
  by_cases h : j = i
  · exact mem_insert.mpr (Or.inl h)
  apply mem_insert_of_mem
  apply mem_biUnion.mpr
  by_cases he : g = T.gate
  swap
  · exact ⟨g,mem_erase.mpr ⟨he,hg⟩,mem_rivals.mpr ⟨h,U.owned hu⟩⟩
  subst g
  have hj : Wire.input j ∈ args C T.gate := by
    rcases U.role T.gate hu with h | h
    · exact h
    obtain ⟨p,hp,he⟩ := slot_of_mem h
    have ht := C.program.lt_of_lines_wires_eq_gate p.1 p.2 _ he
    exact ((ht.trans_eq hp).not_ge hle).elim
  obtain ⟨_,q,hq,hn,hjoint⟩ := T.partner j hj (Ne.symm h)
  exact ⟨q,mem_erase.mpr ⟨hn,hq⟩,mem_rivals.mpr
    ⟨h,_,(mem_joint.mp hjoint).2,Or.inl rfl⟩⟩

end QGCT.Quantum.Triples.Assigned
