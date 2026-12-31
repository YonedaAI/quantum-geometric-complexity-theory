module

public import QGCT.Quantum.GuardNeighbors

/-!
# Selecting disjoint triples with forced savings

A candidate has two binary readers and a third binary gate reading
the same input or one of the readers. Assigning the input to control
that reader eliminates all three binary operations. The selected
triples may be adjacent in the original circuit.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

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

end QGCT.Quantum.Guard.Chart
