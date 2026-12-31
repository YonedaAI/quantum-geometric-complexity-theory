module

public import QGCT.BooleanSemantics.BalancedCut

/-!
# Three-edge patterns in a partition of directed arcs

A useful pattern consists of four distinct vertices i, q, j, p with i→q
on Alice's side and both j→p and j→q on Bob's side. Start with two
disjoint arcs of opposite colors. If the third edge is the wrong color,
reverse all directions and choose another incoming edge at p. By first
discarding low-indegree targets this still gives many patterns.
-/

@[expose] public section

noncomputable section

open Finset Equiv
open QGCT.BooleanSemantics

namespace QGCT.Quantum.ArcCut

variable {m : ℕ} {D : Finset (Fin (m * m))}

abbrev Quad (m : ℕ) := Arc m × Arc m

def reverseCut (D : Finset (Fin (m * m))) : Finset (Fin (m * m)) :=
  univ.filter fun k => finProdFinEquiv (finProdFinEquiv.symm k).swap ∈ D

@[simp] lemma mem_reverseCut {i j : Fin m} :
    finProdFinEquiv (i, j) ∈ reverseCut D ↔ finProdFinEquiv (j, i) ∈ D := by
  simp only [reverseCut, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, Prod.swap_prod_mk]

def separate (a b : Arc m) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

instance (a b : Arc m) : Decidable (separate a b) := by unfold separate; infer_instance

def distinct (z : Quad m) : Prop :=
  z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧ separate z.1 z.2

/-- The three specified edges, indexed by the disjoint opposite-color pair. -/
def patterns (D : Finset (Fin (m * m))) : Finset (Quad m) :=
  (activeArcs D ×ˢ activeArcs Dᶜ).filter fun z =>
    separate z.1 z.2 ∧ finProdFinEquiv (z.2.1, z.1.2) ∉ D

lemma mem_patterns {i q j p : Fin m} :
    ((i, q), (j, p)) ∈ patterns D ↔
      distinct ((i, q), (j, p)) ∧ finProdFinEquiv (i, q) ∈ D ∧
        finProdFinEquiv (j, p) ∉ D ∧ finProdFinEquiv (j, q) ∉ D := by
  simp only [patterns, mem_filter, mem_product, mem_activeArcs, mem_compl, distinct]
  tauto

theorem distinct_of_mem {z : Quad m} (hz : z ∈ patterns D) : distinct z :=
  (mem_patterns.mp hz).1

private def incoming (D : Finset (Fin (m * m))) (p : Fin m) : Finset (Fin m) :=
  univ.filter fun r => (r, p) ∈ activeArcs Dᶜ

private def good (D : Finset (Fin (m * m))) (t : ℕ) : Finset (Arc m) :=
  (activeArcs Dᶜ).filter fun b => t + 2 ≤ (incoming D b.2).card

private lemma good_card (D : Finset (Fin (m * m))) (t : ℕ) :
    (activeArcs Dᶜ).card - m * (t + 2) ≤ (good D t).card := by
  let bad := (activeArcs Dᶜ).filter fun b => ¬ t + 2 ≤ (incoming D b.2).card
  have hbad : bad.card ≤ m * (t + 2) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)]
    have h (p : Fin m) : (bad.filter (fun b => b.2 = p)).card ≤ t + 2 := by
      by_cases hp : t + 2 ≤ (incoming D p).card
      · have he : bad.filter (fun b => b.2 = p) = ∅ := by
          apply eq_empty_of_forall_notMem
          rintro ⟨j, p'⟩ h
          obtain ⟨hx, rfl⟩ := mem_filter.mp h
          exact (mem_filter.mp hx).2 hp
        simp [he]
      apply le_trans _ (not_le.mp hp).le
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨j, p'⟩ h
        obtain ⟨hx, rfl⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).1⟩
      · intro u hu v hv h
        exact Prod.ext h ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    exact (sum_le_sum fun p _ => h p).trans_eq (by simp)
  have he : (good D t).card + bad.card = (activeArcs Dᶜ).card :=
    card_filter_add_card_filter_not _
  omega

private def candidates (D : Finset (Fin (m * m))) (t : ℕ) : Finset (Quad m) :=
  (activeArcs D ×ˢ good D t).filter fun z => separate z.1 z.2

private lemma disjoint_choices (D : Finset (Fin (m * m))) (b : Arc m) :
    (activeArcs D).card - 4 * m ≤ ((activeArcs D).filter (fun a => separate a b)).card := by
  let ends : Finset (Fin m) := {b.1, b.2}
  let bad : Finset (Arc m) := (ends ×ˢ univ) ∪ (univ ×ˢ ends)
  have hends : ends.card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have hbad : bad.card ≤ 4 * m := by
    apply (card_union_le _ _).trans
    rw [card_product, card_product, card_univ, Fintype.card_fin, mul_comm m]
    have := Nat.mul_le_mul_right m hends
    omega
  apply le_trans (Nat.sub_le_sub_left hbad _)
  apply (le_card_sdiff bad (activeArcs D)).trans
  apply card_le_card
  intro a ha
  have h := (mem_sdiff.mp ha).2
  simp only [bad, ends, mem_union, mem_product, mem_insert, mem_singleton, mem_univ,
    and_true, true_and] at h
  exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1, by unfold separate; tauto⟩

private lemma candidates_card (D : Finset (Fin (m * m))) (t : ℕ) :
    ((activeArcs D).card - 4 * m) * ((activeArcs Dᶜ).card - m * (t + 2)) ≤
      (candidates D t).card := by
  apply le_trans (Nat.mul_le_mul_left _ (good_card D t))
  rw [candidates, card_filter, sum_product, sum_comm]
  calc
    _ = ∑ _ ∈ good D t, ((activeArcs D).card - 4 * m) := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun b _ => ?_
      simpa only [card_filter] using disjoint_choices D b

private def wrong (D : Finset (Fin (m * m))) (t : ℕ) : Finset (Quad m) :=
  (candidates D t).filter fun z => finProdFinEquiv (z.2.1, z.1.2) ∈ D

private def alternatives (D : Finset (Fin (m * m))) (z : Quad m) : Finset (Fin m) :=
  incoming D z.2.2 \ {z.2.1, z.1.2}

private def choices (D : Finset (Fin (m * m))) (t : ℕ) : Finset (Quad m × Fin m) :=
  (wrong D t ×ˢ univ).filter fun z => z.2 ∈ alternatives D z.1

private lemma choices_card (D : Finset (Fin (m * m))) (t : ℕ) :
    (wrong D t).card * t ≤ (choices D t).card := by
  rw [choices, card_filter, sum_product]
  calc
    _ = ∑ _ ∈ wrong D t, t := by simp
    _ ≤ _ := by
      refine sum_le_sum fun z hz => ?_
      have h := (mem_filter.mp (mem_product.mp
        (mem_filter.mp (mem_filter.mp hz).1).1).2).2
      have he : ({z.2.1, z.1.2} : Finset (Fin m)).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      have ha : t ≤ (alternatives D z).card := (show t ≤
        (incoming D z.2.2).card - ({z.2.1, z.1.2} : Finset (Fin m)).card by omega).trans
          (le_card_sdiff _ _)
      simpa using ha

private lemma choices_reverse (D : Finset (Fin (m * m))) (t : ℕ) :
    (choices D t).card ≤ (patterns (reverseCut D)).card * m := by
  let e : Quad m × Fin m → Quad m × Fin m :=
    fun ⟨⟨⟨i, q⟩, ⟨j, p⟩⟩, r⟩ => (((q, j), (p, r)), i)
  apply le_trans _ (show ((patterns (reverseCut D)) ×ˢ (univ : Finset (Fin m))).card ≤
    (patterns (reverseCut D)).card * m by simp)
  apply card_le_card_of_injOn e
  · rintro ⟨⟨⟨i, q⟩, ⟨j, p⟩⟩, r⟩ hx
    obtain ⟨hu, hr⟩ := mem_filter.mp hx
    obtain ⟨hz, hjq⟩ := mem_filter.mp (mem_product.mp hu).1
    obtain ⟨hb, hs⟩ := mem_filter.mp hz
    obtain ⟨hjp, hjp'⟩ := mem_activeArcs.mp (mem_filter.mp (mem_product.mp hb).2).1
    obtain ⟨hrp, hrp'⟩ := mem_activeArcs.mp (mem_filter.mp (mem_sdiff.mp hr).1).2
    have hr' := (mem_sdiff.mp hr).2
    simp only [mem_insert, mem_singleton] at hr'
    refine mem_product.mpr ⟨mem_patterns.mpr ?_, mem_univ _⟩
    rw [mem_reverseCut, mem_reverseCut, mem_reverseCut]
    refine ⟨?_, hjq, mem_compl.mp hrp', mem_compl.mp hjp'⟩
    exact ⟨hs.2.2.1, Ne.symm hrp, hs.2.2.2, Ne.symm (fun h => hr' (Or.inr h)),
      hjp, Ne.symm (fun h => hr' (Or.inl h))⟩
  · exact (show Function.Injective e by
      rintro ⟨⟨⟨i,q⟩,⟨j,p⟩⟩,r⟩ ⟨⟨⟨i',q'⟩,⟨j',p'⟩⟩,r'⟩ he
      simp [e] at he
      obtain ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩ := he
      rfl).injOn

/-- A general, finite-size inequality with a free indegree threshold t. -/
theorem pattern_count (D : Finset (Fin (m * m))) {t : ℕ} (ht : t ≤ m) :
    ((activeArcs D).card - 4 * m) * ((activeArcs Dᶜ).card - m * (t + 2)) * t ≤
      ((patterns D).card + (patterns (reverseCut D)).card) * m := by
  have he : (wrong D t).card +
      ((candidates D t).filter fun z => finProdFinEquiv (z.2.1, z.1.2) ∉ D).card =
      (candidates D t).card := card_filter_add_card_filter_not _
  have h : (candidates D t).card ≤ (patterns D).card + (wrong D t).card := by
    rw [← he, add_comm]
    apply Nat.add_le_add_right
    apply card_le_card
    intro z hz
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hz
    obtain ⟨hp, hs⟩ := mem_filter.mp h₁
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, (mem_filter.mp hb).1⟩, hs, h₂⟩
  apply le_trans (Nat.mul_le_mul_right _ ((candidates_card D t).trans h))
  rw [add_mul, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) ((choices_card D t).trans (choices_reverse D t))

theorem active_sum (D : Finset (Fin (m * m))) :
    (activeArcs D).card + (activeArcs Dᶜ).card = m * (m - 1) := by
  let arcs : Finset (Arc m) := univ.filter fun a => a.1 ≠ a.2
  have he : (activeArcs D).card + (activeArcs Dᶜ).card = arcs.card := by
    simpa only [arcs, activeArcs, filter_filter, mem_compl] using
      (card_filter_add_card_filter_not (s := arcs) (fun a => finProdFinEquiv a ∈ D))
  rw [he]
  unfold arcs
  rw [card_filter, Fintype.sum_prod_type]
  have h (i : Fin m) : (∑ j : Fin m, if i ≠ j then 1 else 0) = m - 1 := by
    have he : univ.filter (fun j => i ≠ j) = univ.erase i := by ext j; simp [ne_comm]
    rw [← card_filter, he, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  simp only [h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- A balanced cut contains at least m^4 / 320 patterns in one direction
when m ≥ 32. Diagonal entries may belong to either party. -/
theorem balanced_patterns (h : Balanced D) (hm : 32 ≤ m) :
    m ^ 4 ≤ 320 * (patterns D).card ∨
      m ^ 4 ≤ 320 * (patterns (reverseCut D)).card := by
  unfold Balanced at h
  have hc := active_sum D
  have hs : m * (m - 1) + m = m ^ 2 := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_self m), sq]
  have ha : m ^ 2 ≤ 4 * ((activeArcs D).card - 4 * m) := by
    have : 32 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm
    omega
  have hb : m ^ 2 ≤ 4 * ((activeArcs Dᶜ).card - m * (m / 8 + 2)) := by
    have he : 8 * (m / 8 + 2) + 4 ≤ 2 * m := by omega
    have ht := Nat.mul_le_mul_left m he
    nlinarith [Nat.sub_add_cancel (show m * (m / 8 + 2) ≤ (activeArcs Dᶜ).card by nlinarith)]
  have ht : m ≤ 10 * (m / 8) := by omega
  have hcount := pattern_count D (show m / 8 ≤ m from Nat.div_le_self _ _)
  have hall : m ^ 4 ≤ 160 * ((patterns D).card + (patterns (reverseCut D)).card) := by
    apply le_of_mul_le_mul_right _ (show 0 < m by omega)
    have hx := Nat.mul_le_mul (Nat.mul_le_mul ha hb) ht
    nlinarith
  omega

end QGCT.Quantum.ArcCut
