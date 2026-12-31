module

public import QGCT.Quantum.SparseBackbone

/-!
# Arbitrary assignments in a directed rectangle

Before deleting inputs, allow arbitrary settings from the low active
rows to the high columns. A changed permutation must replace the
chosen head by one of those high columns or an exceptional column.
Its previous owner cannot be another low row or an exceptional row.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Backbone

variable {m k : ℕ} {S : Finset (Fin (m*m))}

def rectangle (m k : ℕ) : Finset (Fin (m*m)) :=
  (((high m (2*k)).filter (fun p => p.val < m/2)) ×ˢ
    (univ.filter fun q : Fin m => m/2 ≤ q.val)).image finProdFinEquiv

@[simp] lemma mem_rectangle {p q : Fin m} :
    finProdFinEquiv (p,q) ∈ rectangle m k ↔
      p ∈ high m (2*k) ∧ p.val < m/2 ∧ m/2 ≤ q.val := by
  simp [rectangle,and_assoc]

lemma rectangle_subset (m k : ℕ) : rectangle m k ⊆ freeArcs m (2*k) := by
  intro e he
  obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective e
  obtain ⟨hp,hp',hq⟩ := mem_rectangle.mp he
  rw [mem_free,mem_removable]
  exact ⟨hp,mem_high.mpr ((mem_high.mp hp).trans (hp'.le.trans hq)),
    fun h => (hp'.trans_le hq).not_ge h.1⟩

lemma card_rectangle (hm : 60*k+50 ≤ m) :
    m*m ≤ 5 * (rectangle m k).card ∧ (rectangle m k).card ≤ (m/2) * m := by
  let a : Fin m := ⟨3*(2*k)+4,by omega⟩
  let b : Fin m := ⟨m/2,by omega⟩
  have he : rectangle m k = (Ico a b ×ˢ Ici b).image finProdFinEquiv := by
    unfold rectangle
    congr 2
    · ext i; simp [a,b,Fin.le_def,Fin.lt_def]
    · ext i; simp [b,Fin.le_def]
  rw [he,card_image_of_injective _ finProdFinEquiv.injective,card_product,Fin.card_Ico,Fin.card_Ici]
  dsimp [a,b]
  constructor
  · have h₁ : 2*m ≤ 5*(m/2 - (3*(2*k)+4)) := by omega
    have h₂ : m ≤ 2*(m-m/2) := by omega
    have h := Nat.mul_le_mul h₁ h₂
    rw [Nat.mul_assoc 2, Nat.mul_assoc 5, Nat.mul_left_comm _ 2, Nat.mul_left_comm 5 2] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  · exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem rectangle_survives (hm : 60*k+50 ≤ m) (hs : S ⊆ rectangle m k) (u : BitString (m*m)) :
    ZeroResilient (Elimination.restrict (directedHamiltonian m) S u)
      (freeArcs m (2*k) \ S) k := by
  intro U hU e he R hR hcard z
  obtain ⟨he,heu⟩ := mem_sdiff.mp he
  obtain ⟨he,hes⟩ := mem_sdiff.mp he
  obtain ⟨⟨i,j⟩,ha,rfl⟩ := mem_image.mp he
  have hij : i ≠ j := by
    rintro rfl
    exact (mem_removable.mp ha).2.2 ⟨le_rfl,Nat.le_add_right _ _⟩
  let A := R.image (fun x => (finProdFinEquiv.symm x : Arc m).1)
  let H := R.image (fun x => (finProdFinEquiv.symm x : Arc m).2)
  let X := insert i (insert j (A ∪ H))
  let B := (high m (2*k))ᶜ \ X
  have hx : X.card ≤ 2*k+2 := by
    have h₁ : A.card ≤ R.card := card_image_le
    have h₂ : H.card ≤ R.card := card_image_le
    have := card_union_le A H
    have := card_insert_le j (A ∪ H)
    have := card_insert_le i (insert j (A ∪ H))
    unfold X
    omega
  have hB : X.card ≤ B.card := by
    have h := card_add_card_compl (high m (2*k))
    rw [high_card (by omega), Fintype.card_fin] at h
    exact le_trans (by omega) (le_card_sdiff X (high m (2*k))ᶜ)
  have hd : Disjoint X B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hlow {p : Fin m} (hp : p ∈ high m (2*k)) : p ∉ B :=
    fun h => mem_compl.mp (mem_sdiff.mp h).1 hp
  obtain ⟨π,hπ,hij',hg⟩ := Triangle.prescribed (i := i) (j := j)
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hij hd hB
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
      p ∉ B ∧ q ∉ B ∧ (p ∈ X ∨ p.val < m/2) ∧ (q ∈ X ∨ m/2 ≤ q.val) := by
    rcases mem_union.mp h with h | h
    · obtain ⟨hp,hp',hq⟩ := mem_rectangle.mp (hs h)
      have hqh := mem_high.mpr ((mem_high.mp hp).trans (hp'.le.trans hq))
      exact ⟨hlow hp,hlow hqh,Or.inr hp',Or.inr hq⟩
    · have hp : p ∈ A := mem_image.mpr ⟨_,h,by rw [Equiv.symm_apply_apply]⟩
      have hq : q ∈ H := mem_image.mpr ⟨_,h,by rw [Equiv.symm_apply_apply]⟩
      have hp' : p ∈ X := by simp [X,hp]
      have hq' : q ∈ X := by simp [X,hq]
      exact ⟨disjoint_left.mp hd hp',disjoint_left.mp hd hq',Or.inl hp',Or.inl hq'⟩
  have noPair (p : Fin m) (hpi : p ≠ i) (hp : p ∉ B) (hq : π p ∉ B)
      (hl : p ∈ X ∨ p.val < m/2) (hh : π p ∈ X ∨ m/2 ≤ (π p).val) : False := by
    rcases hg p hpi with h | h | ⟨hv,hv',hlt,_⟩
    · exact hp h
    · exact hq h
    have h₁ := hl.resolve_left (fun h => mem_compl.mp hv (mem_union_left _ h))
    have h₂ := hh.resolve_left (fun h => mem_compl.mp hv' (mem_union_left _ h))
    exact (h₁.trans_le h₂).not_ge hlt.le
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
      obtain ⟨hp,hq,hl,hh⟩ := hcoords h
      exact noPair p he hp hq hl hh
    obtain ⟨h₁,h₂⟩ := notMem_union.mp hsr
    have h₃ : finProdFinEquiv (p,π p) ∉ U := by
      by_cases he : p = i
      · simpa [he,hij'] using heu
      exact hsup _ he
    simp [mix,x,h₁,h₂,h₃,matrixBits_finProdFinEquiv]
  refine ⟨x,y,fun l hl => by simp [x,mix,hl],fun l hl => (Function.update_of_ne hl _ _).symm,
    fun h => ?_⟩
  obtain ⟨ρ,_,hρ⟩ := directedHamiltonian_iff.mp (h.symm.trans htrue)
  have hρi : ρ i ≠ j := by
    intro h
    have h' := hρ i
    simp [mix,h,hes,y] at h'
  have change (p : Fin m) (hp : π p ≠ ρ p) : finProdFinEquiv (p,ρ p) ∈ S ∪ R := by
    by_contra h
    obtain ⟨h₁,h₂⟩ := notMem_union.mp h
    have hne : finProdFinEquiv (p,ρ p) ≠ finProdFinEquiv (i,j) := by
      intro h'
      obtain ⟨hpi,hpj⟩ := Prod.mk.inj (finProdFinEquiv.injective h')
      exact hρi (hpi ▸ hpj)
    have h' := hρ p
    simp [mix,y,Function.update_of_ne hne,x,h₁,h₂,matrixBits_finProdFinEquiv,hp] at h'
  have hi : π i ≠ ρ i := fun h => hρi (h.symm.trans hij')
  obtain ⟨p,hp⟩ := π.surjective (ρ i)
  have hpi : p ≠ i := fun h => hi (h ▸ hp)
  have hp' : π p ≠ ρ p := fun h => hpi (ρ.injective (h.symm.trans hp))
  obtain ⟨_,hQ,_,hh⟩ := hcoords (change _ hi)
  obtain ⟨hP,_,hl,_⟩ := hcoords (change _ hp')
  exact noPair p hpi hP (hp.symm ▸ hQ) hl (hp.symm ▸ hh)

end QGCT.Quantum.Backbone
