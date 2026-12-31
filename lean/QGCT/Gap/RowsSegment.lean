module

public import QGCT.Gap.RowsQuota

/-!
# Testing all unprotected entries of one color in the current row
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

def Vacant (C : Fin m → Fin k) (u : Fin m) (M : Mask m) (g : Fin k) :=
  ∀ i, C i = g → M (arc u i) = none

theorem patch_arc :
    patch M false u A B (arc u i) = if i ∈ A then some (decide (i ∈ B)) else M (arc u i) :=
  patch_slot (d := false)

theorem patch_clean (h : Clean C (insert u H) z M) (hg : g ≠ C u)
    (ha : A ⊆ heads C z g) (B : Finset (Fin m)) :
    Clean C (insert u H) z (patch M false u A B) := by
  intro i j h'
  by_cases hh : arc i j ∈ A.image (slot false u)
  · obtain ⟨v,hv,he⟩ := mem_image.mp hh
    obtain ⟨rfl,rfl⟩ := arc_eq.mp (show arc u v = arc i j from he)
    obtain ⟨hz,hc⟩ := mem_heads.mp (ha hv)
    exact ⟨mem_insert_self _ _,by rwa [hc,ne_comm],by rwa [hc]⟩
  simp only [patch,ite_eq_right hh] at h'
  exact h _ _ h'

theorem patch_vacant {b : Fin k} (h : Vacant C u M b)
    (ha : A ⊆ heads C z g) (hbg : b ≠ g) (B : Finset (Fin m)) :
    Vacant C u (patch M false u A B) b := by
  intro i hi
  have hn : i ∉ A := fun e => hbg (hi.symm.trans (mem_heads.mp (ha e)).2)
  rw [patch_arc,ite_eq_right hn,h i hi]

theorem patch_admissible (h : Admissible C H u M) (hf : Vacant C u M g)
    (ha : A ⊆ heads C z g) (hb : B.card ≤ cap C H g) :
    Admissible C H u (patch M false u A B) := by
  intro b
  by_cases e : b = g
  · subst b
    apply le_trans _ hb
    apply card_le_card
    intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    rw [patch_arc,hf i (mem_part.mp hi).2] at hm
    split at hm
    · simpa using hm
    contradiction
  apply le_trans _ (h b)
  apply card_le_card
  intro i hi
  obtain ⟨hi,hm⟩ := mem_filter.mp hi
  have hn : i ∉ A := fun hh => e ((mem_part.mp hi).2.symm.trans (mem_heads.mp (ha hh)).2)
  rw [patch_arc,ite_eq_right hn] at hm
  exact mem_filter.mpr ⟨hi,hm⟩

theorem segment (hs : Room C H) (hz : Safe C H z)
    (hu : u ∉ H) (hu' : u ≠ z (C u)) (hg : g ≠ C u)
    (hc : Clean C (insert u H) z M) (hq : Admissible C H u M) (hf : Vacant C u M g) :
    Segment (heads C z g) (cap C H g) (arc u)
      (fun A B => test (patch M false u A B)) := by
  constructor
  · intro A ha B _ hb i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hi',he⟩ := mem_heads.mp hi
    have hv : i ≠ z (C i) := by rwa [he]
    have hne : u ≠ i := fun e => hg (he.symm.trans (congrArg C e.symm))
    apply (patch_admissible hq hf ha hb).essential hs (patch_clean hc hg ha B) hz hu hu' hv hne
    rw [patch_arc,ite_eq_right hn,hf i he]
  intro A _ B hb _ i hi a
  exact patch_next (d := false) (mem_sdiff.mp hi).2 hb (hf i (mem_heads.mp (mem_sdiff.mp hi).1).2) a

end QGCT.Gap.Slices.Cut.Rows
