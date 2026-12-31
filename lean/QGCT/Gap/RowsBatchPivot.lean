module

public import QGCT.Gap.RowsCount
public import QGCT.Gap.CutBoostMono

/-!
# Batch premiums at a row pivot

For the rounded premium use 2q positions per block. At least
2q+3 positions are available for the base charge.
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
variable {N : ℕ}

def pay (N q d : ℕ) : ℝ :=
  N*(2*(q:ℝ)+3)+boost N (2*q) (2*q-d)

theorem Enough.pay_le (h : Enough C q) (N : ℕ)
    (hh : ∀ g, (part C H g).card ≤ d+1) (g : Fin k) :
    pay N q d ≤ N*(↑((part C univ g).card-1:ℕ):ℝ) +
      boost N ((part C univ g).card-1) (cap C H g) := by
  specialize h g
  specialize hh g
  unfold block at h
  have hn : 2*(q:ℝ)+3 ≤ (↑((part C univ g).card-1:ℕ):ℝ) := by
    exact_mod_cast (show 2*q+3 ≤ (part C univ g).card-1 by omega)
  have hb : 2*q-d ≤ cap C H g := by unfold cap; omega
  exact add_le_add (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    (Nat.cast_le.mpr (boost_mono N (by omega) hb))

theorem Enough.batch_tasks (h : Enough C q)
    (hh : ∀ g, (part C H g).card ≤ d+1) (hd : d < 2*q)
    (hz : Safe C H z) (hu : u ∉ H) (hu' : u ≠ z (C u))
    (hout : ∀ M, Clean C (insert u H) z M → Fund (test M) N r)
    (hj : ∀ g ∈ J, g ≠ C u) (hc : Clean C (insert u H) z M)
    (hq : Admissible C H u M) (hf : ∀ g ∈ J, Vacant C u M g) :
    Fund (test M) N (r + J.card*pay N q d) := by
  induction J using Finset.induction_on generalizing M with
  | empty => simpa using hout M hc
  | @insert g J hn ih =>
    have hg := hj g (mem_insert_self _ _)
    have ha := hf g (mem_insert_self _ _)
    have ht : ∀ B ⊆ heads C z g, B.card ≤ cap C H g →
        Fund (test (patch M false u (heads C z g) B)) N (r + J.card*pay N q d) := by
      intro B _ hb
      apply ih (fun s hs => hj _ (mem_insert_of_mem hs))
        (patch_clean hc hg Subset.rfl _) (patch_admissible hq ha Subset.rfl hb)
      intro s he
      exact patch_vacant (g := g) (z := z) (hf _ (mem_insert_of_mem he)) Subset.rfl
        (fun e => hn (e ▸ he)) B
    have hs := h.room fun i => (hh i).trans hd
    have he := (segment hs hz hu hu' hg hc hq ha).batch ht
    rw [patch_empty,heads_card hz] at he
    apply he.mono
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith only [h.pay_le N hh g]

theorem Enough.batch_pivot (h : Enough C q)
    (hh : ∀ g, (part C H g).card ≤ d+1) (hd : d < 2*q)
    (hz : Safe C H z) (hu : u ∉ H) (hu' : u ≠ z (C u))
    (hout : ∀ M, Clean C (insert u H) z M → Fund (test M) N r)
    (hc : Clean C H z M) :
    Fund (test M) N (r + ((k:ℝ)-1)*pay N q d) := by
  let J := univ.erase (C u)
  have hj : ∀ g ∈ J, g ≠ C u := fun g he => (mem_erase.mp he).1
  have hf : ∀ g ∈ J, Vacant C u M g := fun _ _ i _ => hc.free hu i
  have hp := h.batch_tasks hh hd hz hu hu' hout hj
    (hc.mono (subset_insert _ _)) (hc.admissible hu) hf
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt (C u).isLt)
  simpa [J,card_erase_of_mem,Nat.cast_sub hk] using hp

end QGCT.Gap.Slices.Cut.Rows
