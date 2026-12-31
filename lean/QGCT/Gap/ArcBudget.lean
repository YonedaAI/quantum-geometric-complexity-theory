module

public import QGCT.Gap.ArcScreen

/-!
# Paying for selected outputs and changes with a single gate budget

On creation of a selected output no new test is charged. For
other gates, two new tests would force one parent to change twice
in an order that already charged one of those tests.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin m}

variable {A : Screen n m} {P : Family A}

namespace Family

def fee (P : Family A) (f : BooleanFunction n) := if f ∈ P.select then 1 else 0

def Budget (P : Family A) (S : Pool n) (h : BooleanFunction n) :=
  (P.paid (insert h S)).card + P.fee h ≤ (P.paid S).card + 1

theorem output_step (P : Family A) (S : Pool n) (h : BooleanFunction n) :
    (P.outputs (insert h S)).card ≤ (P.outputs S).card + P.fee h := by
  by_cases he : h ∈ P.select
  · rw [fee,ite_eq_left he]
    apply le_trans _ (card_insert_le h (P.outputs S))
    apply card_le_card
    intro g hg
    obtain ⟨hg,hh⟩ := mem_outputs.mp hg
    exact mem_insert.mpr ((Set.mem_insert_iff.mp hg).imp_right fun hm => mem_outputs.mpr ⟨hm,hh⟩)
  rw [fee,ite_eq_right he,add_zero]
  apply card_le_card
  intro g hg
  obtain ⟨hg,hh⟩ := mem_outputs.mp hg
  rcases hg with rfl|hg
  · exact (he hh).elim
  exact mem_outputs.mpr ⟨hg,hh⟩

theorem fresh (hi : i ∈ P.paid (insert h S) \ P.paid S) :
    P.Charges h i ∧ i ∉ P.paid S := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨f,hf,hc⟩ := mem_paid.mp hi
  rcases hf with rfl|hf
  · exact ⟨hc,hn⟩
  exact (hn (first hf hc)).elim

theorem reserved (hh : h ∈ P.select) (hc : ∀ i, P.Charges h i → i ∈ P.paid S) :
    P.Budget S h := by
  unfold Budget fee
  rw [ite_eq_left hh]
  apply Nat.add_le_add_right
  apply card_le_card
  intro i hi
  by_contra hn
  exact hn (hc _ (fresh (mem_sdiff.mpr ⟨hi,hn⟩)).1)

theorem ordinary (hh : h ∉ P.select) (hc : ∀ i j, i < j → P.Charges h i → P.Charges h j →
    i ∈ P.paid S ∨ j ∈ P.paid S) : P.Budget S h := by
  have hl : (P.paid (insert h S) \ P.paid S).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ui,ni⟩ := fresh hi
    obtain ⟨uj,nj⟩ := fresh hj
    rcases lt_trichotomy i j with he|he|he
    · exact (nj ((hc i j he ui uj).resolve_left ni)).elim
    · exact he
    exact (ni ((hc j i he uj ui).resolve_left nj)).elim
  unfold Budget fee
  rw [ite_eq_right hh,add_zero,add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hl _)

theorem subsumed (P : Family A) (hf : f ∈ S) (he : A.active h ⊆ A.active f) :
    P.Budget S h := by
  by_cases hh : h ∈ P.select
  · apply reserved hh
    intro i hi
    exact first hf ⟨he hi.1,.inl (Screen.earlier_mono he ((selected hh).mp hi).2)⟩
  exact ordinary hh (fun _ _ hij hi hj => Or.inr (P.later hf (he hj.1) (he hi.1) hij))

theorem collide (P : Family A) (hf : f ∈ S) (hg : g ∈ S)
    (hu : A.active h ⊆ A.active f ∪ A.active g) (hij : i < j)
    (hi : i ∈ A.active h) (hj : j ∈ A.active h) (he : A.Earlier h i) :
    i ∈ P.paid S ∨ j ∈ P.paid S := by
  obtain ⟨k,hk,hh⟩ := he
  have h₁ := mem_union.mp (hu hi)
  have h₂ := mem_union.mp (hu hj)
  rcases mem_union.mp (hu hh) with hw|hw
  · rcases h₁ with ht|ht
    · exact Or.inl (P.later hf ht hw hk)
    rcases h₂ with hv|hv
    · exact Or.inr (P.later hf hv hw (hk.trans hij))
    exact Or.inr (P.later hg hv ht hij)
  rcases h₁ with ht|ht
  · rcases h₂ with hv|hv
    · exact Or.inr (P.later hf hv ht hij)
    exact Or.inr (P.later hg hv hw (hk.trans hij))
  exact Or.inl (P.later hg ht hw hk)

theorem correct (P : Family A) (hf : f ∈ S) (hg : g ∈ S)
    (hu : A.active h ⊆ A.active f ∪ A.active g) (he : ¬ A.Wrong h) : P.Budget S h := by
  apply ordinary (fun hh => he (P.wrong _ hh) : h ∉ P.select)
  exact fun _ _ hij hi hj => P.collide hf hg hu hij hi.1 hj.1
    (hi.2.resolve_right fun hr => he hr.1)

theorem split (P : Family A) (hf : f ∈ S) (hg : g ∈ S)
    (hu : A.active h = A.active f ∪ A.active g) (h₁ : A.Wrong f) (h₂ : A.Wrong g) :
    P.Budget S h := by
  have hl : A.active f ⊆ A.active h := hu.symm ▸ subset_union_left
  have hr : A.active g ⊆ A.active h := hu.symm ▸ subset_union_right
  by_cases hh : h ∈ P.select
  · apply reserved hh
    intro i hi
    rcases mem_union.mp (hu.subset hi.1) with he|he
    · exact first hf (nested_charge hh h₁ hl hi he)
    exact first hg (nested_charge hh h₂ hr hi he)
  apply ordinary hh
  intro i j hij hi hj
  rcases hi.2 with he|⟨_,he⟩
  · exact P.collide hf hg hu.subset hij hi.1 hj.1 he
  left
  rcases mem_union.mp (hu.subset hi.1) with ht|ht
  · exact first hf ⟨ht,.inr ⟨h₁,avoids_anti hl he⟩⟩
  exact first hg ⟨ht,.inr ⟨h₂,avoids_anti hr he⟩⟩

end Family

end QGCT.Gap.Library.Arc
