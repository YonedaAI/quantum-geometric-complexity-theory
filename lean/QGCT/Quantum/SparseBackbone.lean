module

public import QGCT.Quantum.DescendingCycle
public import QGCT.Quantum.ZeroResilience

/-!
# A sparse support for surviving arbitrary deletions

Reserve the first 3k+4 vertices and every arc descending by at most
k+3 positions. All other nondiagonal arcs can be deleted freely.
To test one of them, attach each of the k exceptional tails to a
clean reserve vertex, then descend on consecutive ordinary vertices.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Backbone

variable {m k : ℕ}

def high (m k : ℕ) : Finset (Fin m) := univ.filter fun p => 3*k+4 ≤ p.val

def short (p q : Fin m) (k : ℕ) : Prop := q ≤ p ∧ p.val ≤ q.val + (k+3)

instance (p q : Fin m) (k : ℕ) : Decidable (short p q k) := by unfold short; infer_instance

def removable (m k : ℕ) : Finset (Arc m) :=
  (high m k ×ˢ high m k).filter fun a => ¬short a.1 a.2 k

def freeArcs (m k : ℕ) := (removable m k).image finProdFinEquiv

@[simp] lemma mem_high {p : Fin m} : p ∈ high m k ↔ 3*k+4 ≤ p.val := by simp [high]

@[simp] lemma mem_removable {p q : Fin m} :
    (p,q) ∈ removable m k ↔ p ∈ high m k ∧ q ∈ high m k ∧ ¬short p q k := by
  simp only [removable, mem_filter, mem_product, and_assoc]

@[simp] lemma mem_free {p q : Fin m} :
    finProdFinEquiv (p,q) ∈ freeArcs m k ↔ (p,q) ∈ removable m k := by
  simp [freeArcs]

lemma high_card (hm : 3*k+4 < m) : (high m k).card = m - (3*k+4) := by
  have he : high m k = Ici (⟨3*k+4, hm⟩ : Fin m) := by ext p; simp [Fin.le_def]
  rw [he, Fin.card_Ici]

private lemma small_steps :
    ((high m k ×ˢ high m k).filter fun a => short a.1 a.2 k).card ≤
      (high m k).card * (k+4) := by
  let S := (high m k ×ˢ high m k).filter fun a => short a.1 a.2 k
  have h (p : Fin m) : (S.filter fun a => a.1 = p).card ≤ k+4 := by
    let r : Fin m := ⟨p.val - (k+3), by omega⟩
    have hcard : (Icc r p).card ≤ k+4 := by rw [Fin.card_Icc]; dsimp [r]; omega
    apply le_trans _ hcard
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨x,y⟩ h
      obtain ⟨hx, rfl⟩ := mem_filter.mp h
      obtain ⟨hy, hbound⟩ := (mem_filter.mp hx).2
      exact mem_Icc.mpr ⟨show r.val ≤ y.val from Nat.sub_le_iff_le_add.mpr hbound, hy⟩
    · intro a ha b hb h
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := high m k)
    (fun _ ha => (mem_product.mp (mem_filter.mp ha).1).1)]
  exact (sum_le_card_nsmul _ _ _ (fun p _ => h p)).trans_eq (smul_eq_mul _ _)

theorem card_free (hm : 3*k+4 < m) :
    (m-(3*k+4)) * (m-(4*k+8)) ≤ (freeArcs m k).card := by
  rw [freeArcs, card_image_of_injective _ finProdFinEquiv.injective]
  have h := card_filter_add_card_filter_not (s := high m k ×ˢ high m k)
    (fun a => short a.1 a.2 k)
  rw [card_product, high_card hm] at h
  have hb := small_steps (m := m) (k := k)
  rw [high_card hm] at hb
  rw [show m-(4*k+8) = m-(3*k+4)-(k+4) by omega, Nat.mul_sub_left_distrib]
  apply Nat.sub_le_iff_le_add.mpr
  rw [← h, add_comm]
  exact Nat.add_le_add le_rfl hb

/-- Test any one selected edge while using no other removable arc.
Every exceptional tail other than i points outside H. -/
theorem witness (hm : 3*k+4 < m) {i j : Fin m} (hij : i ≠ j)
    (A H : Finset (Fin m)) (ha : A.card ≤ k) (hh : H.card ≤ k) :
    ∃ π : Perm (Fin m), π.IsCycleOn Set.univ ∧ π i = j ∧
      (∀ p ∈ A, p ≠ i → π p ∉ H) ∧ ∀ p, p ≠ i → (p, π p) ∉ removable m k := by
  let X := insert i (insert j A)
  let B := (high m k)ᶜ \ (X ∪ H)
  have hx : X.card ≤ k+2 := by
    have := card_insert_le j A
    have := card_insert_le i (insert j A)
    unfold X
    omega
  have hcard : X.card ≤ B.card := by
    have h := card_add_card_compl (high m k)
    rw [high_card hm, Fintype.card_fin] at h
    have := card_union_le X H
    exact le_trans (by omega) (le_card_sdiff (X ∪ H) (high m k)ᶜ)
  have hd : Disjoint X B := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h').2 (mem_union_left _ h)
  have hB {p : Fin m} (hp : p ∈ high m k) : p ∉ B :=
    fun h => mem_compl.mp (mem_sdiff.mp h).1 hp
  obtain ⟨π, hπ, he, hg⟩ := Triangle.prescribed (i := i) (j := j)
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hij hd hcard
  refine ⟨π, hπ, he, fun p hp hpi => ?_, fun p hpi h => ?_⟩
  · have hpx : p ∈ X := mem_insert_of_mem (mem_insert_of_mem hp)
    rcases hg p hpi with hb | hb | ⟨hv, _⟩
    · exact (disjoint_left.mp hd hpx hb).elim
    · exact fun h => (mem_sdiff.mp hb).2 (mem_union_right _ h)
    · exact (mem_compl.mp hv (mem_union_left _ hpx)).elim
  obtain ⟨hp, hq, hs⟩ := mem_removable.mp h
  rcases hg p hpi with hb | hb | ⟨_, _, hlt, hcon⟩
  · exact hB hp hb
  · exact hB hq hb
  have hsub : Ioo (π p) p ⊆ X := by
    intro u hu
    obtain ⟨hqu, hup⟩ := mem_Ioo.mp hu
    by_contra hux
    have huh : u ∈ high m k := mem_high.mpr ((mem_high.mp hq).trans hqu.le)
    have hu' : u ∈ (X ∪ B)ᶜ := mem_compl.mpr (notMem_union.mpr ⟨hux, hB huh⟩)
    exact hqu.not_ge (hcon _ hu' hup)
  have hgap := (card_le_card hsub).trans hx
  rw [Fin.card_Ioo] at hgap
  exact hs ⟨hlt.le, by omega⟩

end QGCT.Quantum.Backbone
