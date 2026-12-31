module

public import QGCT.Quantum.ResidualRounds

/-!
# The single-reader exception estimate with K exposed predecessors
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

lemma readers_sum :
    (∑ g, (D.readers (.gate g)).card) ≤ 2*C.size := by
  have h : (∑ g, (D.readers (.gate g)).card) =
      ∑ g ∈ D.live, (D.parents g).card := by
    simp only [readers,parents,card_filter]
    rw [sum_comm]
  rw [h]
  have h' := sum_le_sum (s:=D.live) (fun g _ => D.parents_card g)
  rw [sum_const,smul_eq_mul,mul_comm] at h'
  exact h'.trans (Nat.mul_le_mul_left _ D.live_le)

def weight (g : Fin C.size) := D.expense (.gate g) + (D.readers (.gate g)).card

def heavy (k : ℕ) := D.live.filter fun g => k < D.weight g

def costly (k : ℕ) := D.active.filter fun i => k < D.expense (.input i)

lemma cost_bound (k : ℕ) (hK : D.bounded K) (hk : 1 ≤ K) :
    k*((D.heavy k).card+(D.costly k).card) ≤ 2*C.size*K+2*C.size := by
  have h₁ : k*(D.heavy k).card ≤ ∑ g, D.weight g := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun _ hg => (mem_filter.mp hg).2.le).trans
      (sum_le_sum_of_subset (subset_univ _))
  have h₂ : k*(D.costly k).card ≤ ∑ i, D.expense (.input i) := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun _ hi => (mem_filter.mp hi).2.le).trans
      (sum_le_sum_of_subset (subset_univ _))
  simp only [weight,sum_add_distrib] at h₁
  rw [Nat.mul_add]
  have := D.readers_sum
  have := D.expense_sum hK hk
  omega

def special (k : ℕ) := insert D.out (D.thin ∪ D.heavy k)

def labels (k : ℕ) := D.active \ (D.candidates ∪ D.costly k ∪ D.near (D.special k))

lemma labels_card (k : ℕ) : D.active.card ≤ (D.labels k).card +
    4*D.remainder + 4*((D.heavy k).card + (D.costly k).card) + 4 := by
  have h := le_card_sdiff (D.candidates ∪ D.costly k ∪ D.near (D.special k)) D.active
  have hs : (D.special k).card ≤ D.thin.card + (D.heavy k).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have := card_union_le D.candidates (D.costly k)
  have := card_union_le (D.candidates ∪ D.costly k) (D.near (D.special k))
  have := D.near_card (D.special k)
  unfold labels remainder
  omega

lemma labels_sub (k : ℕ) : D.labels k ⊆ D.active := sdiff_subset

variable {i : Fin n} {g q : Fin C.size}

lemma label_expense (hi : i ∈ D.labels k) : D.expense (.input i) ≤ k := by
  by_contra! h
  have hm : i ∈ D.costly k := mem_filter.mpr ⟨D.labels_sub _ hi,h⟩
  exact (mem_sdiff.mp hi).2 (mem_union_left _ (mem_union_right _ hm))

open Classical in
lemma not_triple (hi : i ∈ D.labels k) {B : Finset (Fin C.size)}
    (h : D.Triple i B) : False :=
  (mem_sdiff.mp hi).2 (mem_union_left _ (mem_union_left _
    (mem_filter.mpr ⟨D.labels_sub _ hi,B,h⟩)))

lemma outside (hi : i ∈ D.labels k) : i ∉ D.near (D.special k) :=
  fun h => (mem_sdiff.mp hi).2 (mem_union_right _ h)

lemma clean_gate (hl : g ∈ D.live) (h : g ∉ D.special k) :
    g ∈ D.binary ∧ D.weight g ≤ k ∧ g ≠ D.out := by
  simp only [special,mem_insert,mem_union,not_or] at h
  exact ⟨by_contra (fun he => h.2.1 (mem_sdiff.mpr ⟨hl,he⟩)),
    le_of_not_gt (fun he => h.2.2 (mem_filter.mpr ⟨hl,he⟩)),h.1⟩

lemma label_reader (hi : i ∈ D.labels k) (hg : g ∈ D.readers (.input i)) :
    g ∈ D.binary ∧ D.weight g ≤ k ∧ g ≠ D.out :=
  D.clean_gate (mem_filter.mp hg).1 (fun h => D.outside hi
    (D.near_direct h (mem_filter.mp hg).2))

lemma reader_cap (hi : i ∈ D.labels k) : (D.readers (.input i)).card ≤ 2 := by
  by_contra! h
  obtain ⟨g,hg,r,hr,q,hq,h₁,h₂,h₃⟩ := two_lt_card.mp h
  exact D.not_triple hi (B:={g,r,q}) ⟨g,(D.label_reader hi hg).1,r,(D.label_reader hi hr).1,
    q,(D.label_reader hi hq).1,h₁,h₂.symm,h₃.symm,
    (mem_filter.mp hg).2,(mem_filter.mp hr).2,Or.inl (mem_filter.mp hq).2,rfl⟩

def pins (i : Fin n) :=
  D.shield (.input i) ∪ (D.readers (.input i)).biUnion (fun g => D.shield (.gate g))

lemma pins_free (i : Fin n) : Disjoint (D.pins i) D.active := by
  refine disjoint_union_left.mpr ⟨D.shield_free,disjoint_left.mpr ?_⟩
  intro p hp h
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp hp
  exact disjoint_left.mp (D.shield_free) hg h

lemma pins_card (hb : D.Bound P) (hi : i ∈ D.labels k) :
    (D.pins i).card ≤ 3*(k*P) := by
  rw [show 3*(k*P)=k*P+2*(k*P) by omega]
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((D.shield_card hb _).trans (Nat.mul_le_mul_right _ (D.label_expense hi))) ?_)
  refine (Scope.Masking.Anchors.union_cost ?_).trans (Nat.mul_le_mul_right _ (D.reader_cap hi))
  intro g hg
  have h := (D.label_reader hi hg).2.1
  unfold weight at h
  exact (D.shield_card hb _).trans (Nat.mul_le_mul_right _ (by omega))

end Frame

end QGCT.Quantum.Residual
