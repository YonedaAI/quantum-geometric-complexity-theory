module

public import QGCT.Gap.Slices

/-!
# Finite simultaneous hitting by double counting

If every request is met by at least a 1/t fraction of candidates, t
choices suffice to remove half of the remaining requests. The argument
uses exact natural inequalities, including for repeated requests.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {α β : Type*} [Fintype β] [Nonempty β] {t q : ℕ} {R : α → β → Prop}

def Dense (R : α → β → Prop) (t : ℕ) : Prop :=
  ∀ a, Fintype.card β ≤ t * (univ.filter (R a)).card

def Missed (R : α → β → Prop) (S : Finset α) (U : Finset β) : Finset α :=
  S.filter (fun a => ∀ u ∈ U, ¬ R a u)

theorem Dense.some (h : Dense R t) (S : Finset α) :
    ∃ u, S.card ≤ t * (S.filter (fun a => R a u)).card := by
  have he : (∑ u : β, (S.filter (fun a => R a u)).card) =
      ∑ a ∈ S, (univ.filter (R a)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have hu : (∑ _ : β, S.card) ≤ ∑ u : β, t * (S.filter (fun a => R a u)).card := by
    rw [sum_const,smul_eq_mul,card_univ,Nat.mul_comm,← mul_sum,he,mul_sum]
    simpa using sum_le_sum (s := S) (fun a _ => h a)
  obtain ⟨u,_,hh⟩ := exists_le_of_sum_le univ_nonempty hu
  exact ⟨u,hh⟩

theorem Dense.block (h : Dense R t) (S : Finset α) (k : ℕ) :
    ∃ U : Finset β, U.card ≤ k ∧ (t+k)*(Missed R S U).card ≤ t*S.card := by
  induction k with
  | zero => exact ⟨∅,by simp [Missed]⟩
  | succ k ih =>
    obtain ⟨U,hu,hb⟩ := ih
    let A := Missed R S U
    obtain ⟨u,hh⟩ := h.some A
    let B := A.filter fun a => R a u
    let C := A.filter fun a => ¬R a u
    have hm : B.card + C.card = A.card := card_filter_add_card_filter_not _
    have he : Missed R S (insert u U) = C := by
      ext x
      simp only [Missed,C,A,mem_filter,mem_insert]
      grind
    refine ⟨insert u U,(card_insert_le _ _).trans (Nat.add_le_add_right hu _),?_⟩
    rw [he,← add_assoc,Nat.succ_mul]
    apply le_trans _ hb
    change A.card ≤ t*B.card at hh
    change (t+k)*C.card + C.card ≤ (t+k)*A.card
    rw [← hm,Nat.mul_add]
    have ht : t*B.card ≤ (t+k)*B.card := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega

theorem Dense.half (h : Dense R t) (S : Finset α) (ht : 0 < t) :
    ∃ U : Finset β, U.card ≤ t ∧ 2*(Missed R S U).card ≤ S.card := by
  obtain ⟨U,hu,hh⟩ := h.block S t
  refine ⟨U,hu,Nat.le_of_mul_le_mul_left ?_ ht⟩
  rw [← Nat.mul_assoc,Nat.mul_two]
  exact hh

theorem Dense.hit (h : Dense R t) (ht : 0 < t) (S : Finset α) (hq : S.card < 2^q) :
    ∃ U : Finset β, U.card ≤ t*q ∧ ∀ a ∈ S, ∃ u ∈ U, R a u := by
  induction q generalizing S with
  | zero =>
    have hs : S = ∅ := card_eq_zero.mp (by simpa using hq)
    exact ⟨∅,by simp [hs]⟩
  | succ q ih =>
    obtain ⟨U,hu,hh⟩ := h.half S ht
    rw [pow_succ] at hq
    obtain ⟨V,hv,hc⟩ := ih (Missed R S U) (by omega)
    refine ⟨U ∪ V,?_,fun a ha => ?_⟩
    · have he := card_union_le U V
      rw [Nat.mul_succ]
      omega
    by_cases he : ∃ u ∈ U, R a u
    · obtain ⟨u,hU,hR⟩ := he
      exact ⟨u,mem_union_left _ hU,hR⟩
    have hm : a ∈ Missed R S U :=
      mem_filter.mpr ⟨ha,fun u hh hR => he ⟨u,hh,hR⟩⟩
    obtain ⟨v,hV,hR⟩ := hc a hm
    exact ⟨v,mem_union_right _ hV,hR⟩

end QGCT.Gap.Slices
