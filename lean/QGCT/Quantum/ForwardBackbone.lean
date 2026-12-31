module

public import QGCT.Quantum.OrderedExchange
public import QGCT.Quantum.SparseBackbone
public import QGCT.Quantum.TriangleBound

/-!
# Arbitrary signed assignments throughout the upper triangle

Every forward arc on the high vertices may be assigned independently.
Every other removable arc can still be deleted. For a test arc, include
the tails of the extra arbitrary pins among the exceptional vertices.
Avoid their heads when selecting the exact-size clean reserve.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Backbone

variable {m k : ℕ} {S : Finset (Fin (m*m))}

def forward (m k : ℕ) := (Triangle.pairs (high m k)).image finProdFinEquiv

@[simp] lemma mem_forward {p q : Fin m} :
    finProdFinEquiv (p,q) ∈ forward m k ↔ p ∈ high m k ∧ p < q := by
  simp only [forward,mem_image,EmbeddingLike.apply_eq_iff_eq,exists_eq_right,Triangle.pairs,
    mem_filter,mem_product,mem_high]
  omega

lemma forward_subset (m k : ℕ) : forward m k ⊆ freeArcs m k := by
  intro e he
  obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective e
  obtain ⟨hp,hq⟩ := mem_forward.mp he
  exact mem_free.mpr (mem_removable.mpr ⟨hp,mem_high.mpr ((mem_high.mp hp).trans hq.le),
    fun h => hq.not_ge h.1⟩)

lemma forward_card (hm : 3*k+4 < m) : 2*(forward m k).card = (m-(3*k+4))*(m-(3*k+5)) := by
  rw [forward,card_image_of_injective _ finProdFinEquiv.injective]
  have h := Triangle.card_pairs (high m k)
  rw [high_card hm] at h
  rw [show m-(3*k+5) = m-(3*k+4)-1 by omega,Nat.mul_sub_left_distrib,Nat.mul_one,← h]
  omega

theorem forward_survives (hm : 3*k+4 < m) (hs : S ⊆ forward m k) (u : BitString (m*m)) :
    ZeroResilient (Elimination.restrict (directedHamiltonian m) S u)
      (freeArcs m k \ S) k := by
  intro U hU e he R hR hcard z
  obtain ⟨he,heu⟩ := mem_sdiff.mp he
  obtain ⟨he,hes⟩ := mem_sdiff.mp he
  obtain ⟨⟨i,j⟩,ha,rfl⟩ := mem_image.mp he
  have hij : i ≠ j := by
    rintro rfl
    exact (mem_removable.mp ha).2.2 ⟨le_rfl,Nat.le_add_right _ _⟩
  let A := R.image (fun x => (finProdFinEquiv.symm x : Arc m).1)
  let H := R.image (fun x => (finProdFinEquiv.symm x : Arc m).2)
  let X := insert i (insert j A)
  have hx : X.card ≤ k+2 := by
    have h₁ : A.card ≤ R.card := card_image_le
    have := card_insert_le j A
    have := card_insert_le i (insert j A)
    unfold X
    omega
  have hcard' : X.card ≤ ((high m k)ᶜ \ (X ∪ H)).card := by
    have h := card_add_card_compl (high m k)
    rw [high_card hm,Fintype.card_fin] at h
    have h₂ : H.card ≤ R.card := card_image_le
    have := card_union_le X H
    exact le_trans (by omega) (le_card_sdiff (X ∪ H) (high m k)ᶜ)
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq hcard'
  have hd : Disjoint X B := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (hb h')).2 (mem_union_left _ h)
  have hlow {p : Fin m} (hp : p ∈ high m k) : p ∉ B :=
    fun h => mem_compl.mp (mem_sdiff.mp (hb h)).1 hp
  have hi : i ∈ X := mem_insert_self _ _
  obtain ⟨π,hπ,hij',hg⟩ := Triangle.prescribed (j := j) hi
    (mem_insert_of_mem (mem_insert_self _ _)) hij hd hB.ge
  have hsup (p) (hpi : p ≠ i) : finProdFinEquiv (p,π p) ∉ U := by
    intro hu
    obtain ⟨hp,hq,hns⟩ := mem_removable.mp (mem_free.mp (mem_sdiff.mp (hU hu)).1)
    rcases hg p hpi with h | h | ⟨_,_,hlt,hcon⟩
    · exact hlow hp h
    · exact hlow hq h
    have hsub : Ioo (π p) p ⊆ X := by
      intro v hv
      obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hv
      by_contra hvx
      have hvh := mem_high.mpr ((mem_high.mp hq).trans h₁.le)
      exact h₁.not_ge (hcon _ (mem_compl.mpr (notMem_union.mpr ⟨hvx,hlow hvh⟩)) h₂)
    have hgap := (card_le_card hsub).trans hx
    rw [Fin.card_Ioo] at hgap
    exact hns ⟨hlt.le, by omega⟩
  have hcoords {p q : Fin m} (h : finProdFinEquiv (p,q) ∈ S ∪ R) :
      p ∉ B ∧ q ∉ B ∧ (p ∈ X ∨ p < q) := by
    rcases mem_union.mp h with h | h
    · obtain ⟨hp,hq⟩ := mem_forward.mp (hs h)
      exact ⟨hlow hp,hlow (mem_high.mpr ((mem_high.mp hp).trans hq.le)),Or.inr hq⟩
    · have hp : p ∈ A := mem_image.mpr ⟨_,h,by rw [Equiv.symm_apply_apply]⟩
      have hq : q ∈ H := mem_image.mpr ⟨_,h,by rw [Equiv.symm_apply_apply]⟩
      have hp' : p ∈ X := mem_insert_of_mem (mem_insert_of_mem hp)
      exact ⟨disjoint_left.mp hd hp',fun h => (mem_sdiff.mp (hb h)).2
        (mem_union_right _ hq),Or.inl hp'⟩
  let x := mix R z (matrixBits π)
  let y : BitString (m*m) := Function.update x (finProdFinEquiv (i,j)) false
  let F := Elimination.restrict (Elimination.restrict (directedHamiltonian m) S u) U (fun _ => false)
  have htrue : F x = true := by
    apply directedHamiltonian_iff.mpr
    refine ⟨π,hπ,fun p => ?_⟩
    have hsr : finProdFinEquiv (p,π p) ∉ S ∪ R := by
      intro h
      by_cases he : p = i
      · exact notMem_union.mpr ⟨hes,hR⟩ (by simpa [he,hij'] using h)
      obtain ⟨hp,hq,ha⟩ := hcoords h
      rcases hg p he with h | h | ⟨hv,_,hlt,_⟩
      · exact hp h
      · exact hq h
      exact hlt.not_gt (ha.resolve_left (fun h => mem_compl.mp hv (mem_union_left _ h)))
    obtain ⟨h₁,h₂⟩ := notMem_union.mp hsr
    have h₃ : finProdFinEquiv (p,π p) ∉ U := by
      by_cases he : p = i
      · simpa [he,hij'] using heu
      exact hsup _ he
    simp [mix,x,h₁,h₂,h₃,matrixBits_finProdFinEquiv]
  refine ⟨x,y,fun l hl => by simp [x,mix,hl],fun l h => (Function.update_of_ne h _ _).symm,
    fun h => ?_⟩
  obtain ⟨ρ,hρ',hρ⟩ := directedHamiltonian_iff.mp (h.symm.trans htrue)
  have hρi : ρ i ≠ j := by
    intro h
    have h' := hρ i
    simp [mix,h,hes,y] at h'
  apply Triangle.ordered_no_exchange hi hB.symm hd hπ hρ' hg (fun h => hρi (h.symm.trans hij'))
  intro p hp
  apply hcoords
  by_contra h
  obtain ⟨h₁,h₂⟩ := notMem_union.mp h
  have hne : finProdFinEquiv (p,ρ p) ≠ finProdFinEquiv (i,j) := by
    intro h'
    obtain ⟨hpi,hpj⟩ := Prod.mk.inj (finProdFinEquiv.injective h')
    exact hρi (hpi ▸ hpj)
  have h' := hρ p
  simp [mix,y,Function.update_of_ne hne,x,h₁,h₂,matrixBits_finProdFinEquiv,hp] at h'

end QGCT.Quantum.Backbone
