module

public import QGCT.Gap.TourPatch

/-!
# Exposing both directions at a pivot

The block bound applies once per direction in each other block.
All quotas restart at the next pivot.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {d : Bool} {x : BitString (m*m)} {e : Fin (m*m)}
variable {B : Finset (Fin m)} {s z : Bool × Fin k} {J : Finset (Bool × Fin k)}

variable {r L : ℝ}

theorem segment (hs : Space C H) (hu : u ∉ H) (hg : s.2 ≠ C u)
    (hc : Clear C (insert u H) M) (hq : Good C H u M) (hf : Free C H u M s) :
    Segment (fresh C H s.2) (quota C H s.2) (slot s.1 u)
      (fun A B => test (patch M s.1 u A B)) := by
  constructor
  · intro A ha B _ hb i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have he := (mem_fresh.mp hi).2.trans_ne hg
    apply (patch_good hq hg hf ha hb).essential hs (patch_clear hc hg ha s.1 B) hu
      (mem_fresh.mp hi).1 (fun e => he (congrArg C e.symm))
    rw [patch_slot,ite_eq_right hn,hf i hi]
  intro A _ B hb _ i hi a
  exact patch_next (mem_sdiff.mp hi).2 hb (hf i (mem_sdiff.mp hi).1) a

def Rate (C : Fin m → Fin k) (H : Finset (Fin m)) (L : ℝ) :=
  ∀ g, L ≤ ((fresh C H g).card:ℝ) + premium (fresh C H g).card (quota C H g)

theorem tasks (hs : Space C H) (hu : u ∉ H) (hr : Rate C H L)
    (hd : ∀ M, Clear C (insert u H) M → Score (test M) r)
    (hj : ∀ s ∈ J, s.2 ≠ C u) (hc : Clear C (insert u H) M)
    (hq : Good C H u M) (hf : ∀ s ∈ J, Free C H u M s) :
    Score (test M) (r + J.card*L) := by
  induction J using Finset.induction_on generalizing M with
  | empty => simpa using hd M hc
  | @insert s J hn ih =>
    have hg := hj s (mem_insert_self _ _)
    have ha := hf s (mem_insert_self _ _)
    have hh : ∀ B ⊆ fresh C H s.2, B.card ≤ quota C H s.2 →
        Score (test (patch M s.1 u (fresh C H s.2) B)) (r + J.card*L) := by
      intro B _ hb
      apply ih (fun z hz => hj _ (mem_insert_of_mem hz))
        (patch_clear hc hg Subset.rfl _ _) (patch_good hq hg ha Subset.rfl hb)
      intro z hz j hj'
      rw [patch_other hg Subset.rfl (show s ≠ z from fun e => hn (e.symm ▸ hz)) hj']
      exact hf z (mem_insert_of_mem hz) j hj'
    have h := (segment hs hu hg hc hq ha).bound hh
    rw [patch_empty] at h
    apply h.mono
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith only [hr s.2]

theorem pivot (hs : Space C H) (hu : u ∉ H) (hr : Rate C H L)
    (hd : ∀ M, Clear C (insert u H) M → Score (test M) r)
    (hc : Clear C H M) :
    Score (test M) (r + 2*((k:ℝ)-1)*L) := by
  let J := (univ : Finset Bool) ×ˢ (univ.erase (C u))
  have hj : ∀ s ∈ J, s.2 ≠ C u := fun s he => (mem_erase.mp (mem_product.mp he).2).1
  have hf : ∀ s ∈ J, Free C H u M s :=
    fun s _ i hi => hc.free hu (mem_fresh.mp hi).1 _
  have h := tasks hs hu hr hd hj (hc.mono (subset_insert _ _)) (hc.good hu) hf
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt (C u).isLt)
  simpa [J,card_erase_of_mem,Nat.cast_sub hk] using h

end QGCT.Gap.Slices.Cut.Tour
