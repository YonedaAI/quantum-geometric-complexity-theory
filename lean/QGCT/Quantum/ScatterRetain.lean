module

public import QGCT.Quantum.ScatterBlocks

/-!
# Retaining four fifths of both sides of a split

The chosen block may depend on the partition. All permutations and
control assignments are fixed in advance.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

namespace Blocks

variable (B : Blocks m)

lemma average {R : Finset (Fin (m*m))} (ht : T ⊆ arcInputs m) (hr : R ⊆ arcInputs m) :
    ∃ i, 4*min T.card R.card ≤ 5*min (T ∩ B.data i).card (R ∩ B.data i).card := by
  have h : (∑ i, 5*(R.card * B.loss T i + T.card * B.loss R i)) ≤
      ∑ _ : Fin 20, T.card*R.card := by
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul]
    exact (Nat.mul_le_mul_left 5 (Nat.add_le_add (Nat.mul_le_mul_left R.card (B.loss_total ht))
      (Nat.mul_le_mul_left T.card (B.loss_total hr)))).trans_eq (by ring)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨i,?_⟩
  by_cases hT : 0 < T.card
  · by_cases hR : 0 < R.card
    · have h₁ : 5*B.loss T i ≤ T.card := Nat.le_of_mul_le_mul_left
        (show R.card*(5*B.loss T i) ≤ R.card*T.card by linarith only [hi,Nat.zero_le (T.card * B.loss R i)]) hR
      have h₂ : 5*B.loss R i ≤ R.card := Nat.le_of_mul_le_mul_left
        (show T.card*(5*B.loss R i) ≤ T.card*R.card by linarith only [hi,Nat.zero_le (R.card * B.loss T i)]) hT
      have := card_sdiff_add_card_inter T (B.data i)
      have := card_sdiff_add_card_inter R (B.data i)
      unfold loss at h₁ h₂
      omega
    omega
  omega

lemma arc_card (D : Finset (Fin (m*m))) :
    (arcInputs m ∩ D).card = (activeArcs D).card := by
  have he : arcInputs m ∩ D = (activeArcs D).image finProdFinEquiv := by
    ext i
    obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp [arcInputs]
  rw [he,card_image_of_injective _ finProdFinEquiv.injective]

lemma retain (D : Finset (Fin (m*m))) :
    ∃ i, 4*Token.small D ≤ 5*min (B.side i D).card (B.side i D)ᶜ.card := by
  obtain ⟨i,hi⟩ := B.average (T:=arcInputs m ∩ D) (R:=arcInputs m ∩ Dᶜ)
    inter_subset_left inter_subset_left
  rw [arc_card,arc_card] at hi
  refine ⟨i,?_⟩
  rwa [← B.side_compl,B.side_card,B.side_card]

def perms (i : Fin 20) : Family (B.Point i) := (hits (B.Point i)).choose

theorem coverage (D : Finset (Fin (m*m))) :
    ∃ i j M, Match (B.perms i j) (B.side i D) M ∧ Token.small D ≤ 30*M.card := by
  obtain ⟨i,hi⟩ := B.retain D
  obtain ⟨j,M,hm,hc⟩ := (hits (B.Point i)).choose_spec (B.side i D)
  exact ⟨i,j,M,hm,by omega⟩

end Blocks

end QGCT.Quantum.Scatter
