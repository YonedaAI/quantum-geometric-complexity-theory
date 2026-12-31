module

public import QGCT.Gap.RowsSegment

/-!
# Testing one row across all other colors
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
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}

def Yield (C : Fin m → Fin k) (H : Finset (Fin m)) (L : ℝ) :=
  ∀ g, L ≤ (↑((part C univ g).card-1:ℕ):ℝ) + premium ((part C univ g).card-1) (cap C H g)

theorem tasks (hs : Room C H) (hz : Safe C H z) (hu : u ∉ H) (hu' : u ≠ z (C u))
    (hr : Yield C H L) (hd : ∀ M, Clean C (insert u H) z M → Score (test M) r)
    (hj : ∀ g ∈ J, g ≠ C u) (hc : Clean C (insert u H) z M)
    (hq : Admissible C H u M) (hf : ∀ g ∈ J, Vacant C u M g) :
    Score (test M) (r + J.card*L) := by
  induction J using Finset.induction_on generalizing M with
  | empty => simpa using hd M hc
  | @insert g J hn ih =>
    have hg := hj g (mem_insert_self _ _)
    have ha := hf g (mem_insert_self _ _)
    have hh : ∀ B ⊆ heads C z g, B.card ≤ cap C H g →
        Score (test (patch M false u (heads C z g) B)) (r + J.card*L) := by
      intro B _ hb
      apply ih (fun s hs => hj _ (mem_insert_of_mem hs))
        (patch_clean hc hg Subset.rfl _) (patch_admissible hq ha Subset.rfl hb)
      intro s he
      exact patch_vacant (g := g) (z := z) (hf _ (mem_insert_of_mem he)) Subset.rfl (fun e => hn (e ▸ he)) B
    have h := (segment hs hz hu hu' hg hc hq ha).bound hh
    rw [patch_empty,heads_card hz] at h
    apply h.mono
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith only [hr g]

theorem pivot (hs : Room C H) (hz : Safe C H z) (hu : u ∉ H) (hu' : u ≠ z (C u))
    (hr : Yield C H L) (hd : ∀ M, Clean C (insert u H) z M → Score (test M) r)
    (hc : Clean C H z M) :
    Score (test M) (r + ((k:ℝ)-1)*L) := by
  let J := univ.erase (C u)
  have hj : ∀ g ∈ J, g ≠ C u := fun g he => (mem_erase.mp he).1
  have hf : ∀ g ∈ J, Vacant C u M g := fun _ _ i _ => hc.free hu i
  have h := tasks hs hz hu hu' hr hd hj (hc.mono (subset_insert _ _)) (hc.admissible hu) hf
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt (C u).isLt)
  simpa [J,card_erase_of_mem,Nat.cast_sub hk] using h

theorem Room.exists_fresh (h : Room C H) (z : Fin k → Fin m) (g : Fin k) :
    ∃ u ∈ Tour.fresh C H g, u ≠ z (C u) := by
  have ha := h g
  have hh := fresh_card C H g
  have he : 0 < ((Tour.fresh C H g).erase (z g)).card := by
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨u,hu⟩ := card_pos.mp he
  obtain ⟨hu',hu⟩ := mem_erase.mp hu
  exact ⟨u,hu,by rwa [(mem_fresh.mp hu).2]⟩

end QGCT.Gap.Slices.Cut.Rows
