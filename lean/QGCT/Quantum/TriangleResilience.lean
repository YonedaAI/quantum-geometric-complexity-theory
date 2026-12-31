module

public import QGCT.Quantum.TriangleExchange

/-!
# Resilience while fixing a triangular family

Order all forward arcs above the first sixteen vertices by decreasing
head label. Each selected bit is essential after every setting of the
earlier bits. Every bit outside the family remains essential even after
three further arbitrary coordinates are fixed.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open QGCT.BooleanSemantics
open QGCT.Quantum.Elimination (restrict)

namespace QGCT.Quantum

variable {m n k : ℕ}

lemma resilient_of_projections {f : BooleanFunction n} {T E : Finset (Fin n)}
    (he : Disjoint E T)
    (hp : ∀ e ∈ E, ∀ R : Finset (Fin n), e ∉ R → R.card ≤ k →
      ∃ z : BitString n, ∀ x, f (mix (insert e (T ∪ R)) x z) = x e)
    (u : BitString n) : Resilient (restrict f T u) E k := by
  intro e he' R hr hcard v
  obtain ⟨z, hz⟩ := hp e he' R hr hcard
  have het := disjoint_left.mp he he'
  let x := mix R v z
  let y (b : Bool) := Function.update x e b
  have hv (b : Bool) : restrict f T u (y b) = b := by
    let a := mix T u (y b)
    have ha : mix (insert e (T ∪ R)) a z = a := by
      funext j
      by_cases hj : j ∈ insert e (T ∪ R)
      · simp [mix, hj]
      have h' := not_or.mp (mt mem_insert.mpr hj)
      have htr := notMem_union.mp h'.2
      simp [a, y, x, mix, h'.1, htr.1, htr.2]
    have h := hz a
    rw [ha] at h
    exact h.trans (by simp [a, mix, y, het])
  refine ⟨y true, y false, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · have hne : i ≠ e := fun h => hr (h ▸ hi)
    simp [y, x, mix, hne, hi]
  · simp [y, hi]
  · rw [hv, hv]; decide

namespace Triangle

variable {T E : Finset (Fin (m * m))}

def largeVertices (m : ℕ) : Finset (Fin m) := univ.filter fun i => 16 ≤ i.val

def pairs (V : Finset (Fin m)) : Finset (Arc m) :=
  (V ×ˢ V).filter fun a => a.1 < a.2

def upper (m : ℕ) : Finset (Fin (m*m)) := (pairs (largeVertices m)).image finProdFinEquiv

def label (e : Fin (m*m)) : Fin m := (finProdFinEquiv.symm e : Arc m).2

@[simp] lemma mem_upper {i j : Fin m} :
    finProdFinEquiv (i, j) ∈ upper m ↔ 16 ≤ i.val ∧ i < j := by
  simp only [upper, mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, pairs,
    mem_filter, mem_product, largeVertices, mem_univ, true_and]
  omega

lemma upper_subset (m : ℕ) : upper m ⊆ arcInputs m := by
  intro e he
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective e
  exact mem_image.mpr ⟨(i, j), mem_activeArcs.mpr ⟨(mem_upper.mp he).2.ne, mem_univ _⟩, rfl⟩

lemma large_card (hm : 16 < m) : (largeVertices m).card = m - 16 := by
  have he : largeVertices m = Ici (⟨16, hm⟩ : Fin m) := by
    ext i
    simp [largeVertices, Fin.le_def]
  rw [he, Fin.card_Ici]

lemma project_upper (hm : 16 < m) (ht : T ⊆ upper m) {e : Fin (m*m)}
    (he : e ∈ arcInputs m) (het : e ∉ T)
    (hs : e ∈ upper m → ∀ t ∈ T, label e ≤ label t)
    (R : Finset (Fin (m*m))) (hr : e ∉ R) (hcard : R.card ≤ 3) :
    ∃ z : BitString (m*m), ∀ x, directedHamiltonian m (mix (insert e (T ∪ R)) x z) = x e := by
  obtain ⟨⟨i,j⟩, ha, rfl⟩ := mem_image.mp he
  have hij := (mem_activeArcs.mp ha).1
  let A := R.image (fun k => (finProdFinEquiv.symm k : Arc m).1)
  let H := R.image (fun k => (finProdFinEquiv.symm k : Arc m).2)
  let X := insert i (insert j (A ∪ H))
  let B := (largeVertices m)ᶜ \ X
  have hd : Disjoint X B := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hX : X.card ≤ B.card := by
    have ha : A.card ≤ R.card := card_image_le
    have hh : H.card ≤ R.card := card_image_le
    have hx : X.card ≤ 8 := by
      have := card_union_le A H
      have := card_insert_le j (A ∪ H)
      have := card_insert_le i (insert j (A ∪ H))
      unfold X
      omega
    have hb := card_add_card_compl (largeVertices m)
    rw [large_card hm, Fintype.card_fin] at hb
    exact le_trans (by omega) (le_card_sdiff X (largeVertices m)ᶜ)
  have hB {p : Fin m} (h : 16 ≤ p.val) : p ∉ B :=
    fun hp => mem_compl.mp (mem_sdiff.mp hp).1 (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine project (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hij hd hX
    (notMem_union.mpr ⟨het, hr⟩) ?_
  intro p q h
  rcases mem_union.mp h with h | h
  · obtain ⟨hp, hpq⟩ := mem_upper.mp (ht h)
    refine Or.inl ⟨hB hp, hB (hp.trans hpq.le), hpq, fun hpi => ?_⟩
    subst p
    by_cases hji : j ≤ i
    · exact hji.trans hpq.le
    have hs' := hs (mem_upper.mpr ⟨hp, lt_of_not_ge hji⟩) _ h
    simpa only [label, Equiv.symm_apply_apply] using hs'
  · have hp : p ∈ A := mem_image.mpr ⟨_, h, by rw [Equiv.symm_apply_apply]⟩
    have hq : q ∈ H := mem_image.mpr ⟨_, h, by rw [Equiv.symm_apply_apply]⟩
    exact Or.inr ⟨by simp [hp], by simp [hq]⟩

theorem remaining_resilient (hm : 16 < m) (ht : T ⊆ upper m) (u : BitString (m*m)) :
    Resilient (restrict (directedHamiltonian m) T u) (arcInputs m \ upper m) 3 := by
  refine resilient_of_projections (disjoint_left.mpr fun _ he h => (mem_sdiff.mp he).2 (ht h)) ?_ u
  intro e he
  exact project_upper hm ht (mem_sdiff.mp he).1 (fun h => (mem_sdiff.mp he).2 (ht h))
    (fun h => ((mem_sdiff.mp he).2 h).elim)

theorem selected_resilient (hm : 16 < m) (ht : T ⊆ upper m) {e : Fin (m*m)}
    (he : e ∈ upper m) (het : e ∉ T) (hs : ∀ t ∈ T, label e ≤ label t)
    (u : BitString (m*m)) :
    Resilient (restrict (directedHamiltonian m) T u) {e} 3 := by
  refine resilient_of_projections (by simpa using het) ?_ u
  intro i hi
  rw [mem_singleton.mp hi]
  exact project_upper hm ht (upper_subset m he) het (fun _ => hs)

end Triangle
end QGCT.Quantum
