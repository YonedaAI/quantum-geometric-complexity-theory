module

public import QGCT.Gap.RowsInsert

/-!
# Insertion without a prescribed matching

Temporarily remove the new row. At most one potential successor
in its color is lost. After induction there is still a successor
outside the images of the older rows. Splicing immediately before
that successor preserves all previously required edges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}

theorem Order.weaken (h : Order C H S A u v σ) (hs : A ⊆ B) : Order C H S B u v σ :=
  ⟨h.cycle,h.pivot,h.internal,fun i hi => hs (h.hits i hi)⟩

theorem part_erase (C : Fin m → Fin k) (A : Finset (Fin m)) (g : Fin k) (i : Fin m) :
    part C (A.erase i) g = if C i = g then (part C A g).erase i else part C A g := by
  ext j
  by_cases h : C i = g
  · simp [h,and_assoc]
  by_cases h' : j = i
  · simp [h',h]
  simp [h',h]

theorem smaller (hi : i ∉ H)
    (hc : ∀ g, (part C (insert i H) g).card < (part C A g).card) :
    ∀ g, (part C H g).card < (part C (A.erase i) g).card := by
  intro g
  specialize hc g
  rw [part_insert] at hc
  rw [part_erase]
  by_cases he : C i = g
  · rw [ite_eq_left he,card_insert_of_notMem (by simp [hi])] at hc
    rw [ite_eq_left he,card_erase_eq_ite]
    split <;> omega
  rw [ite_eq_right he] at hc ⊢
  exact hc

theorem build (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
    (hn : u ∉ H) (hn' : v ∉ H) (hva : v ∉ A) (hs : H ⊆ S) (ha : A ⊆ S)
    (hc : ∀ g, (part C H g).card < (part C A g).card) :
    ∃ σ, Order C H S A u v σ := by
  induction H using Finset.induction_on generalizing A S with
  | empty =>
    obtain ⟨σ,hσ,he⟩ := arc_exists hu hv hne
    exact ⟨σ,hσ,he,by simp,by simp⟩
  | @insert i H hi ih =>
    have hu' : u ≠ i := fun e => hn (mem_insert.mpr (.inl e))
    have hv' : v ≠ i := fun e => hn' (mem_insert.mpr (.inl e))
    have he := smaller hi hc
    have hh : H ⊆ S.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => hi (e ▸ hj),hs (mem_insert_of_mem hj)⟩
    obtain ⟨σ,hσ⟩ := ih (mem_erase.mpr ⟨hu',hu⟩) (mem_erase.mpr ⟨hv',hv⟩)
      (fun h => hn (mem_insert_of_mem h)) (fun h => hn' (mem_insert_of_mem h))
      (fun h => hva (mem_erase.mp h).2) hh (erase_subset_erase _ ha) he
    have hx := he (C i)
    rw [← hσ.count (C i)] at hx
    obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hx
    obtain ⟨hj,hjC⟩ := mem_part.mp hj
    have hf : j ∉ H.image σ := fun h => hj' (mem_part.mpr ⟨h,hjC⟩)
    exact (hσ.weaken (erase_subset _ _)).splice (hs (mem_insert_self _ _)) hi hu'.symm
      (mem_erase.mp hj).2 (erase_subset_erase _ ha hj) hjC hf
      (fun e => hva (e ▸ (mem_erase.mp hj).2))

theorem route (hne : u ≠ v) (hu : u ∉ H) (hv : v ∉ A)
    (ha : a ∈ A) (hau : a ≠ u) (haH : a ∉ H) (he : C a = C v)
    (hc : ∀ g, (part C H g).card + 2 ≤ (part C A g).card) :
    ∃ σ, Order C H univ A u v σ := by
  have h₁ : ∀ g, (part C (H.erase v) g).card < (part C (A.erase a) g).card := by
    intro g
    have hh := card_le_card (part_mono C g (erase_subset v H))
    specialize hc g
    rw [part_erase C A]
    split
    · rw [card_erase_eq_ite]; split <;> omega
    omega
  have h₂ : A.erase a ⊆ univ.erase v := fun j hj => mem_erase.mpr
    ⟨fun e => hv (e ▸ (mem_erase.mp hj).2),mem_univ _⟩
  obtain ⟨σ,hσ⟩ := build (mem_erase.mpr ⟨hne,mem_univ _⟩)
    (mem_erase.mpr ⟨fun e => hv (e ▸ ha),mem_univ _⟩) hau.symm
    (fun h => hu (mem_erase.mp h).2) (fun h => haH (mem_erase.mp h).2)
    (notMem_erase _ _) (erase_subset_erase _ (subset_univ _)) h₂ h₁
  exact (hσ.weaken (erase_subset _ _)).finish (mem_univ _) (mem_univ _) hne hu ha he

end QGCT.Gap.Slices.Cut.Rows
