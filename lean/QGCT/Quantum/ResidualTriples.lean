module

public import QGCT.Quantum.ResidualAssign

/-!
# Packing triples in the exposed graph

The local packing method of Guard.Triples works on the active
equations alone. The inactive change certificates do not enter
this count.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop}
    (D : Frame C A π)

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

open Classical

def Triple (i : Fin n) (B : Finset (Fin C.size)) : Prop :=
  ∃ g ∈ D.binary, ∃ r ∈ D.binary, ∃ q ∈ D.binary,
    g ≠ r ∧ q ≠ g ∧ q ≠ r ∧
    Wire.input i ∈ (D.form g).deps ∧ Wire.input i ∈ (D.form r).deps ∧
    (Wire.input i ∈ (D.form q).deps ∨ Wire.gate g ∈ (D.form q).deps) ∧ B = {g,r,q}

def candidates := D.active.filter fun i => ∃ B, D.Triple i B

variable {i : Fin n} {B U : Finset (Fin C.size)}

lemma Triple.card (h : D.Triple i B) : B.card = 3 := by
  obtain ⟨g,_,r,_,q,_,h₁,h₂,h₃,_,_,_,rfl⟩ := h
  simp [h₁,h₂.symm,h₃.symm]

lemma Triple.inside (h : D.Triple i B) : B ⊆ D.binary := by
  obtain ⟨g,hg,r,hr,q,hq,_,_,_,_,_,_,rfl⟩ := h
  exact insert_subset hg (insert_subset hr (singleton_subset_iff.mpr hq))

lemma Triple.near_of_meet (h : D.Triple i B) (hm : ¬Disjoint B U) : i ∈ D.near U := by
  obtain ⟨g,_,r,_,q,_,_,_,_,hg,hr,hq,rfl⟩ := h
  obtain ⟨p,hp,hu⟩ := not_disjoint_iff.mp hm
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact D.near_direct hu hg
  · exact D.near_direct hu hr
  rcases hq with hq | hq
  · exact D.near_direct hu hq
  exact D.near_gate hu hq hg

lemma Triple.forcing (h : D.Triple i B) :
    ∃ b, ∀ {S : Finset (Fin n)} (ha : S ⊆ D.active) (z : BitString n), i ∈ S → z i = b →
      Disjoint B (D.simplify ha z).binary := by
  obtain ⟨g,hg,r,_,q,_,_,_,_,hf,hr,hq,rfl⟩ := h
  obtain ⟨b,c,he⟩ := Form.force (D.mem_binary.mp hg) hf
  refine ⟨b,?_⟩
  intro S ha z hi hz
  apply disjoint_left.mpr
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact D.simplify_reader ha z hi hf
  · exact D.simplify_reader ha z hi hr
  rcases hq with hq | hq
  · exact D.simplify_reader ha z hi hq
  exact D.simplify_after ha z (D.binary_subset hg) hq (he _ (by rw [fixRaw,ite_eq_left hi,hz]))

theorem triple_pack :
    ∃ S ⊆ D.active, ∃ z, D.candidates.card ≤ 12*S.card ∧
      ∀ h : S ⊆ D.active, (D.simplify h z).binary.card + 3*S.card ≤ D.binary.card := by
  have h (i) (hi : i ∈ D.candidates) : ∃ B, D.Triple i B := (mem_filter.mp hi).2
  choose! B hb using h
  let Ω := D.candidates.powerset.filter fun S : Finset (Fin n) => Set.PairwiseDisjoint (↑S) B
  have hmem (S) : S ∈ Ω ↔ S ⊆ D.candidates ∧ Set.PairwiseDisjoint (↑S) B :=
    mem_filter.trans (and_congr_left' mem_powerset)
  obtain ⟨S,hs,hm⟩ := exists_max_image Ω Finset.card ⟨∅,by simp [Ω]⟩
  obtain ⟨hS,hd⟩ := (hmem _).mp hs
  have ha : S ⊆ D.active := hS.trans (filter_subset _ _)
  have hcard : (S.biUnion B).card = 3*S.card := by
    rw [card_biUnion hd]
    have h' := sum_congr (s₁:=S) rfl (fun i hi => (hb i (hS hi)).card D)
    simpa [mul_comm] using h'
  have cover : D.candidates ⊆ D.near (S.biUnion B) := by
    intro i hi
    refine (hb _ hi).near_of_meet D ?_
    intro hd'
    have hn : i ∉ S := by
      intro hi'
      have h' := hd'.mono_right (subset_biUnion_of_mem B hi')
      have he := disjoint_self.mp h'
      have := (hb _ hi).card D
      simp [he] at this
    have hin : insert i S ∈ Ω := by
      refine (hmem _).mpr ⟨insert_subset hi hS,?_⟩
      intro p hp q hq hpq
      rcases mem_insert.mp hp with rfl | hpt <;> rcases mem_insert.mp hq with rfl | hqt
      · exact (hpq rfl).elim
      · exact hd'.mono_right (subset_biUnion_of_mem _ hqt)
      · exact (hd'.mono_right (subset_biUnion_of_mem _ hpt)).symm
      exact hd hpt hqt hpq
    have h' := hm _ hin
    rw [card_insert_of_notMem hn] at h'
    omega
  have force (i) (hi : i ∈ S) := (hb i (hS hi)).forcing D
  choose! z hz using force
  refine ⟨S,ha,z,?_,?_⟩
  · have hle := (card_le_card cover).trans (D.near_card _)
    omega
  intro h'
  have hdis : Disjoint (D.simplify h' z).binary (S.biUnion B) := by
    apply disjoint_left.mpr
    intro g hg hbg
    obtain ⟨i,hi,hg'⟩ := mem_biUnion.mp hbg
    exact disjoint_left.mp (hz i hi h' z hi rfl) hg' hg
  rw [← hcard,← card_union_of_disjoint hdis]
  apply card_le_card
  refine union_subset ((D.simplify_binary h' z).trans (Update.binary _)) ?_
  intro g hg
  obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hg
  exact (hb _ (hS hi)).inside D hg

end Frame

end QGCT.Quantum.Residual
