module

public import QGCT.Quantum.LocalForest
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

/-!
# Exhausting three-leaf savings

Minimize the remaining occurrence count plus three per fixed variable.
Among minimizers retain as few free variables as possible. Every further
single assignment removes at most two ordinary occurrences. A variable
with another surviving owner therefore removes at most one occurrence
in each individual piece.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits

namespace QGCT.Quantum.Scope

variable {n g : ℕ} (R : Finset (Fin g)) (F : Fin g → Piece n g)
    {S H U M : Finset (Fin n)}

theorem optimum (hd : Disjoint U S) :
    ∃ H ⊆ U, ∃ z : BitString n,
      bill R (residue F S H z) (weight Sᶜ) + 3*(U.card-H.card) ≤ bill R F (weight Sᶜ) ∧
      ∀ i ∈ H, ∀ b, bill R (residue F S H z) (weight Sᶜ) ≤
        bill R (force (residue F S H z) i b) (weight Sᶜ) + 2 := by
  classical
  let P := U.powerset ×ˢ (univ : Finset (BitString n))
  let score (p : Finset (Fin n) × BitString n) :=
    bill R (residue F S p.1 p.2) (weight Sᶜ) + 3*(U.card-p.1.card)
  have mem (A) (z : BitString n) : (A,z) ∈ P ↔ A ⊆ U := by simp [P]
  obtain ⟨p,hp,hm⟩ := exists_min_image P score ⟨(U,fun _ => false),(mem _ _).mpr le_rfl⟩
  let Q := P.filter fun p' => score p' = score p
  obtain ⟨⟨H,z⟩,hh,hl⟩ := exists_min_image Q (fun p => p.1.card)
    ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hH,he⟩ := mem_filter.mp hh
  have hsub := (mem H z).mp hH
  refine ⟨H,hsub,z,?_,?_⟩
  · have h := he.trans_le (hm (U,z) ((mem _ _).mpr le_rfl))
    simpa [score] using h.trans (show score (U,z) ≤ bill R F (weight Sᶜ) by
      simpa [score] using bill_residue R F S U z (weight Sᶜ))
  intro i hi b
  let r := (H.erase i,Function.update z i b)
  have hr : r ∈ P := (mem _ _).mpr ((erase_subset _ _).trans hsub)
  have hlt : score (H,z) < score r := by
    refine lt_of_le_of_ne (he.trans_le (hm r hr)) ?_
    intro heq
    have h := hl r (mem_filter.mpr ⟨hr,heq.symm.trans he⟩)
    exact (card_erase_lt_of_mem hi).not_ge h
  have hcard := card_le_card hsub
  have hpos := card_pos.mpr (show H.Nonempty from ⟨i,hi⟩)
  change bill R (residue F S H z) (weight Sᶜ) + 3*(U.card-H.card) <
    bill R (residue F S (H.erase i) (Function.update z i b)) (weight Sᶜ) +
      3*(U.card-(H.erase i).card) at hlt
  rw [residue_erase F (hd.mono_left hsub) hi,card_erase_of_mem hi] at hlt
  omega

def loss (i : Fin n) (b : Bool) (w : Wire n g → ℕ) (t : Fin g) :=
  (F t).tally w - (force F i b t).tally w

lemma loss_sum (i : Fin n) (b : Bool) (w : Wire n g → ℕ) :
    (∑ t ∈ R, loss F i b w t) + bill R (force F i b) w = bill R F w := by
  unfold bill
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => Nat.sub_add_cancel (Term.tally_replace _ _ _)

lemma hit_saves {i : Fin n} (hi : i ∉ S) (b : Bool) {t : Fin g} (ht : t ∈ owners R F i) :
    1 ≤ loss F i b (weight Sᶜ) t := by
  have h := (mem_filter.mp ht).2
  have hm := mem_compl.mpr hi
  have hh (j) : (force F i b t).hits j ≤ (F t).hits j := Term.tally_replace _ _ _
  unfold loss
  rw [Term.tally_weight,Term.tally_weight,← add_sum_erase _ _ hm,← add_sum_erase Sᶜ
    (fun j => (force F i b t).hits j) hm,zero_forced]
  have he := sum_le_sum (s:=Sᶜ.erase i) (fun j _ => hh j)
  omega

theorem stable_of_optimum (hd : Disjoint H S) (hM : M ⊆ H)
    (hm : ∀ i ∈ M, 2 ≤ (owners R F i).card)
    (hs : bill R F (weight S) ≤ S.card)
    (hs' : ∀ i ∈ H, ∀ b, S.card ≤ bill R (force F i b) (weight S))
    (hopt : ∀ i ∈ H, ∀ b, bill R F (weight Sᶜ) ≤ bill R (force F i b) (weight Sᶜ) + 2)
    {t} (ht : t ∈ R) : Stable S M (F t) := by
  intro i hi b
  have hi' := hM hi
  constructor
  · obtain ⟨u,hu,hut⟩ := exists_mem_ne (show 1 < (owners R F i).card from hm i hi) t
    let w := weight (g:=g) Sᶜ
    have hh : (loss F i b w t + loss F i b w u) ≤ ∑ a ∈ R, loss F i b w a := by
      have hsub : ({t,u} : Finset (Fin g)) ⊆ R :=
        insert_subset ht (singleton_subset_iff.mpr (mem_filter.mp hu).1)
      simpa [hut.symm] using sum_le_sum_of_subset (f := loss F i b w) hsub
    have h₁ := hit_saves R F (disjoint_left.mp hd hi') b hu
    have h₂ := loss_sum R F i b w
    have h₃ := hopt i hi' b
    have hp : loss F i b w t ≤ 1 := by unfold w at *; omega
    unfold loss force w at hp
    omega
  have h₁ := single_le_sum (f:=loss F i b (weight S)) (fun _ _ => Nat.zero_le _) ht
  have h₂ := loss_sum R F i b (weight S)
  have h₃ := hs' i hi' b
  have hp : loss F i b (weight S) t ≤ 0 := by omega
  exact Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hp)

end QGCT.Quantum.Scope
