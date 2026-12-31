module

public import QGCT.Quantum.GuardAssign

/-!
# Immediate neighborhoods and thin-gate packing

At most four raw inputs are read directly or one gate earlier at
a fixed gate. Thin gates admit an independent set by taking a latest
gate, omitting its predecessors and repeating.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

def inputs (g : Fin C.size) :=
  univ.filter fun i => Wire.input i ∈ (D.form g).deps

def parents (g : Fin C.size) :=
  univ.filter fun h => Wire.gate h ∈ (D.form g).deps

def near (T : Finset (Fin C.size)) :=
  T.biUnion fun g => (D.form g).deps.biUnion
    (Wire.elim (fun i => {i}) D.inputs)

lemma input_card (g : Fin C.size) : (D.inputs g).card ≤ 2 := by
  rw [← card_image_of_injective _
    (show Function.Injective (Wire.input : Fin n → Wire n C.size) from fun _ _ => Wire.input.inj)]
  exact (card_le_card (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)).trans
    (D.form g).card_deps

lemma parents_card (g : Fin C.size) : (D.parents g).card ≤ 2 := by
  rw [← card_image_of_injective _
    (show Function.Injective (Wire.gate : Fin C.size → Wire n C.size) from fun _ _ => Wire.gate.inj)]
  exact (card_le_card (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)).trans
    (D.form g).card_deps

lemma near_card (T : Finset (Fin C.size)) : (D.near T).card ≤ 4*T.card := by
  rw [mul_comm]
  refine Scope.Masking.Anchors.union_cost fun g _ => ?_
  refine (Scope.Masking.Anchors.union_cost ?_).trans (Nat.mul_le_mul_right 2 (D.form g).card_deps)
  intro w _
  cases w with
  | input => simp
  | gate q => exact D.input_card q

variable {T : Finset (Fin C.size)} {i : Fin n} {g q : Fin C.size}

lemma near_direct (hg : g ∈ T) (hi : Wire.input i ∈ (D.form g).deps) : i ∈ D.near T :=
  mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨_,hi,mem_singleton_self _⟩⟩

lemma near_gate (hq : q ∈ T) (hg : Wire.gate g ∈ (D.form q).deps)
    (hi : Wire.input i ∈ (D.form g).deps) : i ∈ D.near T :=
  mem_biUnion.mpr ⟨q,hq,mem_biUnion.mpr ⟨_,hg,mem_filter.mpr ⟨mem_univ _,hi⟩⟩⟩

lemma thin_pack (T : Finset (Fin C.size)) (hT : T ⊆ D.thin) :
    ∃ R ⊆ T, D.Separate R ∧ T.card ≤ 3*R.card := by
  by_cases hn : T.Nonempty
  · let g := T.max' hn
    have hg : g ∈ T := T.max'_mem hn
    let U := T \ insert g (D.parents g)
    have hu : U ⊆ T := sdiff_subset
    have hgu : g ∉ U := by simp [U]
    have hlt : U.card < T.card := card_lt_card ⟨hu,fun h => hgu (h hg)⟩
    obtain ⟨R,hR,hsep,hc⟩ := thin_pack U (hu.trans hT)
    have hgr : g ∉ R := fun h => hgu (hR h)
    have hs := insert_subset hg (hR.trans hu)
    refine ⟨insert g R,hs,⟨hs.trans hT,?_⟩,?_⟩
    · intro p hp q hq he
      have h := (D.prior _ _ he).2
      rcases mem_insert.mp hq with rfl | hq
      · exact (T.le_max' _ (hs hp)).not_gt h
      rcases mem_insert.mp hp with rfl | hp
      · exact (mem_sdiff.mp (hR hq)).2
          (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,he⟩))
      exact hsep.apart p hp q hq he
    rw [card_insert_of_notMem hgr]
    have hrem : T.card - (insert g (D.parents g)).card ≤ U.card := le_card_sdiff _ _
    have := D.parents_card g
    have := card_insert_le g (D.parents g)
    omega
  refine ⟨∅,empty_subset _,⟨empty_subset _,by simp⟩,by simp [not_nonempty_iff_eq_empty.mp hn]⟩
termination_by T.card

end QGCT.Quantum.Guard.Chart
