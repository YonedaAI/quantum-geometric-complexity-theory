module

public import QGCT.Gap.RankCarry

/-!
# Divisibility forced by tight supermodular deficits

Removing one element of sufficiently large marginal loss does not
increase the mean deficit. Repeat down to the prescribed size. If
all subsets of that size have the full required average, the very
first removal already witnesses divisibility by the ambient size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {E A X : Finset ℕ} {d : Finset ℕ → ℕ} {b t : ℕ}

structure Deficit (E : Finset ℕ) (d : Finset ℕ → ℕ) : Prop where
  empty : d ∅ = 0
  square : ∀ A ⊆ E, ∀ B ⊆ E, d A + d B ≤ d (A ∪ B) + d (A ∩ B)

namespace Deficit

theorem erase_sum (h : Deficit E d) (ha : A ⊆ E) (hx : X ⊆ A) :
    (∑ i ∈ X, d (A.erase i)) + d A ≤ X.card * d A + d (A \ X) := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert i X hi ih =>
    have hs := h.square (A.erase i) ((erase_subset _ _).trans ha) (A \ X)
      (sdiff_subset.trans ha)
    have hu : A.erase i ∪ (A \ X) = A := by
      ext j
      simp only [mem_union,mem_erase,mem_sdiff]
      by_cases he : j = i
      · subst j
        simp [hi]
      tauto
    have ht : A.erase i ∩ (A \ X) = A \ insert i X := by
      ext j
      simp only [mem_inter,mem_erase,mem_sdiff,mem_insert]
      tauto
    specialize ih ((subset_insert _ _).trans hx)
    rw [hu,ht] at hs
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    omega

theorem drop (h : Deficit E d) (ha : A ⊆ E) (hp : 0 < A.card) :
    ∃ X ⊆ A, X.card + 1 = A.card ∧ A.card * d X ≤ X.card * d A := by
  obtain ⟨j,hj,hm⟩ := exists_min_image A (fun i => d (A.erase i)) (card_pos.mp hp)
  have hs := h.erase_sum ha (show A ⊆ A by rfl)
  rw [show A \ A = ∅ by simp,h.empty,add_zero] at hs
  have hl : A.card * d (A.erase j) ≤ ∑ i ∈ A, d (A.erase i) := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := A) (fun i hi => hm i hi)
  have he : (A.erase j).card + 1 = A.card := card_erase_add_one hj
  refine ⟨A.erase j,erase_subset _ _,he,?_⟩
  have ht := congrArg (· * d A) he
  rw [Nat.succ_mul] at ht
  omega

theorem thin_to (h : Deficit E d) {A : Finset ℕ} (ha : A ⊆ E) (ht : 0 < t) (hc : t ≤ A.card) :
    ∃ U ⊆ A, U.card = t ∧ A.card * d U ≤ t * d A := by
  by_cases he : t = A.card
  · exact ⟨A,by rfl,he.symm,by rw [he]⟩
  obtain ⟨X,hx,hh,hu⟩ := h.drop ha (by omega)
  obtain ⟨U,hs,hv,hw⟩ := h.thin_to (hx.trans ha) ht (by omega)
  refine ⟨U,hs.trans hx,hv,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X.card by omega)
  linarith only [Nat.mul_le_mul_left A.card hw,Nat.mul_le_mul_left t hu]
termination_by A.card
decreasing_by omega

theorem rigidity (h : Deficit E d) (ht : 0 < t) (hc : t < E.card) (hb : d E ≤ b)
    (hl : ∀ U ⊆ E, U.card = t → t*b ≤ E.card*d U) : E.card ∣ b := by
  obtain ⟨X,hx,hh,hu⟩ := h.drop (show E ⊆ E by rfl) (by omega)
  obtain ⟨U,hs,hv,hw⟩ := h.thin_to hx ht (by omega)
  have he : E.card * d X = X.card * b := by
    apply le_antisymm (hu.trans (Nat.mul_le_mul_left _ hb))
    apply Nat.le_of_mul_le_mul_left _ ht
    linarith only [Nat.mul_le_mul_left X.card (hl _ (hs.trans hx) hv),
      Nat.mul_le_mul_left E.card hw]
  have hm : E.card * d X + b = E.card * b := by
    rw [he,← Nat.succ_mul,Nat.succ_eq_add_one,hh]
  apply (Nat.dvd_add_iff_right (dvd_mul_right E.card (d X))).mpr
  rw [hm]
  exact dvd_mul_right _ _

end Deficit

end QGCT.Gap.Slices
