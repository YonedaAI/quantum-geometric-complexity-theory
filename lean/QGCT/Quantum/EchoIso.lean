module

public import QGCT.Quantum.EchoEdge

/-!
# Edge isoperimetry inside a fiber of at most 2^h words
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {I : Type} [Fintype I] {x y z : I → Bool} {i j : I}
    {F G : Finset (I → Bool)} {h : ℕ}

open scoped Classical

private lemma split_coord (h : 1 < F.card) :
    ∃ i, ∃ L M : Finset (I → Bool), L ⊂ F ∧ M ⊂ F ∧ F = L ∪ M ∧
      ∀ x ∈ L, ∀ y ∈ M, x i ≠ y i := by
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  let L := F.filter fun z => z i = x i
  let M := F.filter fun z => z i ≠ x i
  refine ⟨i,L,M,⟨filter_subset _ _,fun h => hi.symm (mem_filter.mp (h hy)).2⟩,
    ⟨filter_subset _ _,fun h => (mem_filter.mp (h hx)).2 rfl⟩,?_,?_⟩
  · ext z
    simp [L,M]
    tauto
  intro v hv u hu he
  exact (mem_filter.mp hu).2 (he.symm.trans (mem_filter.mp hv).2)

lemma edge_power (F : Finset (I → Bool)) : 2^edges F ≤ F.card^F.card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : 1 < F.card
    · obtain ⟨i,L,M,hL,hM,he,hc⟩ := split_coord h
      have hd : Disjoint L M := disjoint_left.mpr fun _ h h' => hc _ h _ h' rfl
      rw [he,card_union_of_disjoint hd]
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (divide hc))
      rw [pow_add,pow_add]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (ih _ hL) (ih _ hM))).trans
        (growth L.card M.card)
    have hs : edges F = 0 := by
      apply sum_eq_zero
      intro x hx
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      have he := card_le_one.mp (show F.card ≤ 1 by omega) _ (mem_filter.mp hi).2 _ hx
      have hh := congrFun he i
      simp at hh
    rcases (show F.card = 0 ∨ F.card = 1 by omega) with h|h <;> simp [h,hs]

/-- Directed internal edges of a binary cube. Each coordinate flip
contributes once at each endpoint when both belong to F. -/
theorem edge_bound (hc : F.card ≤ 2^h) : edges F ≤ h*F.card := by
  have h' := (edge_power F).trans (Nat.pow_le_pow_left hc F.card)
  rw [← pow_mul] at h'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h'

end QGCT.Quantum.Echo
