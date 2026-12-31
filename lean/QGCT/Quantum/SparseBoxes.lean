module

public import QGCT.Quantum.SparseCode

/-!
# Disjoint binary subcubes and average certificate size

For each object choose a partial assignment of bits to a fixed set of
coordinates. If every two partial assignments disagree at a coordinate
specified by both, the associated subcubes of the Boolean cube are
pairwise disjoint. AM–GM gives the average number of specified bits.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SparseCode

variable {X P : Type*} [Fintype X] [Fintype P]

def box (z : P → Bool) (E : Finset P) : Finset (P → Bool) := by
  classical
  exact Fintype.piFinset fun p => if p ∈ E then {z p} else univ

lemma mem_box (z a : P → Bool) (E : Finset P) : a ∈ box z E ↔ ∀ p ∈ E, a p = z p := by
  classical
  rw [box,Fintype.mem_piFinset]
  constructor
  · intro h p hp
    simpa [hp] using h p
  · intro h p
    by_cases hp : p ∈ E
    · simp [hp,h p hp]
    · simp [hp]

lemma card_box (z : P → Bool) (E : Finset P) :
    (box z E).card = 2^(Fintype.card P-E.card) := by
  classical
  rw [box,Fintype.card_piFinset,← card_compl,← prod_const]
  have h : Eᶜ = univ.filter fun p => p ∉ E := by ext; simp
  rw [h,prod_filter]
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ E <;> simp [hp]

theorem disjoint_boxes (z : X → P → Bool) (E : X → Finset P)
    (h : ∀ i j, (∀ p ∈ E i, p ∈ E j → z i p = z j p) → i = j) :
    ∑ i, 2^(Fintype.card P-(E i).card) ≤ 2^Fintype.card P := by
  classical
  have hd : Set.PairwiseDisjoint (↑(univ : Finset X)) (fun i => box (z i) (E i)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a ha ha'
    exact hij (h i j (fun p hp hp' =>
      ((mem_box _ _ _).mp ha p hp).symm.trans ((mem_box _ _ _).mp ha' p hp')))
  have ht := card_le_univ ((univ : Finset X).biUnion (fun i => box (z i) (E i)))
  rw [card_biUnion hd] at ht
  simpa only [card_box,Fintype.card_fun,Fintype.card_bool] using ht

theorem box_entropy (z : X → P → Bool) (E : X → Finset P)
    (h : ∀ i j, (∀ p ∈ E i, p ∈ E j → z i p = z j p) → i = j)
    {N : ℕ} (hx : Fintype.card X = 2^N) :
    N*Fintype.card X ≤ ∑ i, (E i).card := by
  let _ : Nonempty X := Fintype.card_pos_iff.mp (hx.symm ▸ (show 0 < 2^N by positivity))
  have ht := (amgm (fun i => 2^(Fintype.card P-(E i).card))).trans
    (Nat.pow_le_pow_left (disjoint_boxes z E h) (Fintype.card X))
  rw [prod_pow_eq_pow_sum] at ht
  have he : (2:ℕ)^(N*Fintype.card X + ∑ i, (Fintype.card P-(E i).card)) ≤
      2^(Fintype.card P*Fintype.card X) := by
    rw [pow_add,pow_mul,← hx,pow_mul]
    exact ht
  have hs : (∑ i, (Fintype.card P-(E i).card)) + ∑ i, (E i).card =
      Fintype.card P*Fintype.card X := by
    rw [← sum_add_distrib]
    have h' (i) : Fintype.card P - (E i).card + (E i).card = Fintype.card P :=
      Nat.sub_add_cancel (card_le_univ _)
    simp only [h',sum_const,card_univ,smul_eq_mul,mul_comm]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  omega

end QGCT.Quantum.SparseCode
