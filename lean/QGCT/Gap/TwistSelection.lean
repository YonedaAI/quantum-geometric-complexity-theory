module

public import QGCT.Gap.TwistScore

/-!
# A maximal feasible selection in order of decreasing weight

Every rejected item has a saturated constraint whose selected
items have at least its weight. This property is maintained by
adding a minimum-weight item last.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Priority

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {α β : Type} [DecidableEq α] [DecidableEq β]

variable {I : α → Finset β} {x : α → ℝ} {b : β → ℕ} {F S : Finset α}

def used (I : α → Finset β) (S : Finset α) (j : β) :=
  ∑ t ∈ S, if j ∈ I t then (1:ℕ) else 0

structure Selection (I : α → Finset β) (x : α → ℝ) (b : β → ℕ)
    (F S : Finset α) : Prop where
  subset : S ⊆ F
  fits : ∀ j, used I S j ≤ b j
  blocked : ∀ u ∈ F, u ∉ S → ∃ j ∈ I u, used I S j = b j ∧
    ∀ t ∈ S, j ∈ I t → x u ≤ x t

theorem exists_selection (I : α → Finset β) (x : α → ℝ) (b : β → ℕ) (F : Finset α) :
    ∃ S, Selection I x b F S := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hp
    · exact ⟨∅,Subset.rfl,by simp [used],by simp⟩
    obtain ⟨a,ha,hmin⟩ := F.exists_min_image x hp
    obtain ⟨S,h⟩ := ih (F.erase a) (erase_ssubset ha)
    have hs := h.subset.trans (erase_subset _ _)
    have hn : a ∉ S := fun hz => notMem_erase _ _ (h.subset hz)
    have he (j) : used I (insert a S) j = (if j ∈ I a then 1 else 0) + used I S j :=
      sum_insert hn
    by_cases hw : ∀ j, used I (insert a S) j ≤ b j
    · refine ⟨insert a S,insert_subset ha hs,hw,?_⟩
      intro u hu hv
      obtain ⟨hu',hv'⟩ := not_or.mp (mt mem_insert.mpr hv)
      obtain ⟨j,hj,hb,hg⟩ := h.blocked u (mem_erase.mpr ⟨hu',hu⟩) hv'
      have hf := hw j
      rw [he,hb] at hf
      have hna : j ∉ I a := by split at hf <;> first | assumption | omega
      refine ⟨j,hj,by rw [he,ite_eq_right hna,zero_add,hb],?_⟩
      intro t ht htj
      rcases mem_insert.mp ht with rfl|ht
      · exact False.elim (hna htj)
      exact hg t ht htj
    push Not at hw
    obtain ⟨j,hj⟩ := hw
    rw [he] at hj
    have := h.fits j
    refine ⟨S,hs,h.fits,?_⟩
    intro u hu hv
    by_cases hua : u = a
    · subst u
      split at hj
      · exact ⟨j,by assumption,by omega,fun t ht _ => hmin t (hs ht)⟩
      omega
    exact h.blocked _ (mem_erase.mpr ⟨hua,hu⟩) hv

structure Charge (I : α → Finset β) (x : α → ℝ) (b : β → ℕ)
    (F S : Finset α) (q : β → ℝ) : Prop where
  pos : ∀ j, 0 ≤ q j
  active : ∀ j, q j = 0 ∨ used I S j = b j
  upper : ∀ t ∈ S, ∀ j ∈ I t, q j ≤ score (x t)
  lower : ∀ u ∈ F, u ∉ S → ∃ j ∈ I u, score (x u) ≤ q j

omit [DecidableEq α] in
theorem Selection.charge (h : Selection I x b F S) (hp : ∀ t, 0 ≤ x t) :
    ∃ q, Charge I x b F S q := by
  let support j := F.filter fun u => j ∈ I u ∧ used I S j = b j ∧
    ∀ t ∈ S, j ∈ I t → x u ≤ x t
  have hm (j) : ∃ y : ℝ, 0 ≤ y ∧ (y = 0 ∨ used I S j = b j) ∧
      (∀ t ∈ S, j ∈ I t → y ≤ score (x t)) ∧
      ∀ u ∈ support j, score (x u) ≤ y := by
    rcases (support j).eq_empty_or_nonempty with he|he
    · exact ⟨0,le_rfl,.inl rfl,fun _ _ _ => score_pos _,by simp [he]⟩
    obtain ⟨u,hu,hg⟩ := exists_max_image _ (fun u => score (x u)) he
    obtain ⟨_,_,hb,hv⟩ := mem_filter.mp hu
    exact ⟨_,score_pos _,.inr hb,fun t ht hj => increasing (hp _) (hv t ht hj),hg⟩
  choose q hq using hm
  refine ⟨q,fun j => (hq j).1,fun j => (hq j).2.1,fun t ht j hj => (hq j).2.2.1 t ht hj,?_⟩
  intro u hu hv
  obtain ⟨j,hj,hb,hg⟩ := h.blocked u hu hv
  exact ⟨j,hj,(hq j).2.2.2 u (mem_filter.mpr ⟨hu,hj,hb,hg⟩)⟩

end QGCT.Gap.Cover.Priority
