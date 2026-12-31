module

public import QGCT.Quantum.ForwardDensity

/-!
# Simultaneous indexing of almost half the matrix

All forward arcs on the high vertices are independent table entries.
Every address uses only the common set of short descents and arcs
touching the four low vertices. All remaining entries stay zero.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Backbone

variable {m : ℕ} {D : Finset (Fin (m*m))}

def controls (m : ℕ) := arcInputs m \ freeArcs m 0

lemma controls_subset (m : ℕ) : controls m ⊆ arcInputs m := sdiff_subset

lemma controls_disjoint (m : ℕ) : Disjoint (forward m 0) (controls m) :=
  disjoint_left.mpr fun _ he h => (mem_sdiff.mp h).2 (forward_subset _ _ he)

lemma controls_card (hm : 4 < m) : (controls m).card ≤ 12*m := by
  have hs : freeArcs m 0 ⊆ arcInputs m := by
    intro e he
    obtain ⟨⟨i,j⟩,ha,rfl⟩ := mem_image.mp he
    have hij : i ≠ j := by
      rintro rfl
      exact (mem_removable.mp ha).2.2 ⟨le_rfl,Nat.le_add_right _ _⟩
    exact mem_image.mpr ⟨(i,j),mem_activeArcs.mpr ⟨hij,mem_univ _⟩,rfl⟩
  have hc : (controls m).card + (freeArcs m 0).card = (arcInputs m).card :=
    card_sdiff_add_card_eq_card hs
  have hu : (arcInputs m).card ≤ m*m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have := forward_residual (k := 0) hm
  omega

theorem forward_selector (hm : 4 < m) {e} (he : e ∈ forward m 0) :
    ∃ z : BitString (m*m), (∀ t, t ∉ controls m → z t = false) ∧
      ∀ x, directedHamiltonian m (mix (forward m 0) x z) = x e := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
  have hij := (mem_forward.mp he).2.ne
  let X := ({i,j} : Finset (Fin m))
  have hx : X.card = 2 := card_pair hij
  have hb : X.card ≤ ((high m 0)ᶜ \ X).card := by
    have h := card_add_card_compl (high m 0)
    rw [high_card hm,Fintype.card_fin] at h
    exact le_trans (by omega) (le_card_sdiff X (high m 0)ᶜ)
  obtain ⟨B,hb',hB⟩ := exists_subset_card_eq hb
  have hd : Disjoint X B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hb' h')).2 h
  have hlow {p : Fin m} (hp : p ∈ high m 0) : p ∉ B :=
    fun h => mem_compl.mp (mem_sdiff.mp (hb' h)).1 hp
  have hi : i ∈ X := mem_insert_self _ _
  obtain ⟨π,hπ,hij',hg⟩ := Triangle.prescribed (j := j) hi (by simp [X]) hij hd hB.ge
  have hnon : (Set.univ : Set (Fin m)).Nontrivial := ⟨i,Set.mem_univ _,j,Set.mem_univ _,hij⟩
  have hsup (p) (hpi : p ≠ i) : finProdFinEquiv (p,π p) ∈ controls m := by
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(p,π p),mem_activeArcs.mpr
      ⟨(hπ.apply_ne hnon (Set.mem_univ p)).symm,mem_univ _⟩,rfl⟩,?_⟩
    intro h
    obtain ⟨hp,hq,hns⟩ := mem_removable.mp (mem_free.mp h)
    rcases hg p hpi with h | h | ⟨_,_,hlt,hcon⟩
    · exact hlow hp h
    · exact hlow hq h
    have hsub : Ioo (π p) p ⊆ X := by
      intro v hv
      obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hv
      by_contra hvx
      have hvh := mem_high.mpr ((mem_high.mp hq).trans h₁.le)
      exact h₁.not_ge (hcon _ (mem_compl.mpr (notMem_union.mpr ⟨hvx,hlow hvh⟩)) h₂)
    have hgap := (card_le_card hsub).trans hx.le
    rw [Fin.card_Ioo] at hgap
    exact hns ⟨hlt.le,by omega⟩
  let z := mix (controls m) (matrixBits π) (fun _ => false)
  refine ⟨z,fun t ht => by simp [z,mix,ht],fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [directedHamiltonian_iff]
  constructor
  · rintro ⟨ρ,hρ,hx⟩
    have hsame : π i = ρ i := by
      by_contra hn
      apply Triangle.ordered_no_exchange hi hB.symm hd hπ hρ hg hn
      intro p hp
      have h : finProdFinEquiv (p,ρ p) ∈ forward m 0 := by
        by_contra ht
        have he' := hx p
        simp [mix,z,ht,matrixBits_finProdFinEquiv,hp] at he'
      obtain ⟨hl,hlt⟩ := mem_forward.mp h
      exact ⟨hlow hl,hlow (mem_high.mpr ((mem_high.mp hl).trans hlt.le)),Or.inr hlt⟩
    have h := hx i
    simpa [mix,← hsame,hij',he] using h
  intro he'
  refine ⟨π,hπ,fun p => ?_⟩
  by_cases hpi : p = i
  · simp [mix,hpi,hij',he,he']
  have hs := hsup _ hpi
  have hf := disjoint_right.mp (controls_disjoint m) hs
  simp [mix,z,hf,hs,matrixBits_finProdFinEquiv]

theorem forward_index (hm : 4 < m) (hd : Disjoint D (controls m)) :
    ArcCut.Embeds D ↥(D ∩ forward m 0) := by
  let S := D ∩ forward m 0
  choose query hz h using fun i : ↥S => forward_selector hm (mem_inter.mp i.property).2
  let table (d : ↥S → Bool) (e) := if h : e ∈ S then d ⟨e,h⟩ else false
  refine ⟨table,query,fun d i => ?_⟩
  let x := mix D (table d) (query i)
  have hx : mix (forward m 0) x (query i) = x := by
    funext e
    by_cases ht : e ∈ forward m 0
    · simp [mix,ht]
    by_cases he : e ∈ D
    · have hs : e ∉ S := fun h => ht (mem_inter.mp h).2
      have hz' := hz i e (disjoint_left.mp hd he)
      simp [x,mix,table,he,ht,hs,hz']
    simp [x,mix,ht,he]
  have h' := h i x
  rw [hx] at h'
  exact h'.trans (by simp [x,mix,table,(mem_inter.mp i.property).1])

end QGCT.Quantum.Backbone
