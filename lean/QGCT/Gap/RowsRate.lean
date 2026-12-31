module

public import QGCT.Gap.RowsTail
public import QGCT.Gap.TourCount

/-!
# Counting the row premium

During the first q rounds each block has allowance for at least
half of the 2q tested positions used in the estimate. During the
next q rounds the allowance falls linearly to one.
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

def block (q : ℕ) := 2*q + 4

def Enough (C : Fin m → Fin k) (q : ℕ) := ∀ g, block q ≤ (part C univ g).card

theorem Enough.room (h : Enough C q) (hh : ∀ g, (part C H g).card ≤ 2*q) : Room C H := by
  intro g
  specialize h g
  specialize hh g
  unfold block at h
  omega

theorem Enough.safe (h : Enough C q) : ∃ z, Safe C ∅ z := by
  have hp (g) : 0 < (part C univ g).card := (by unfold block; omega : 0 < block q).trans_le (h g)
  choose z hz using fun g => card_pos.mp (hp g)
  exact ⟨z,fun g => ⟨(mem_part.mp (hz g)).2,notMem_empty _⟩⟩

def tested (q d : ℕ) : ℝ := if d < q then 2*(q:ℝ) else 4*(q:ℝ)-2*d

def charge (q d : ℕ) : ℝ := 2*(q:ℝ)+3+tested q d/2-Real.sqrt (2*q)/4

theorem Enough.gain (h : Enough C q) (hd : d < 2*q) (hh : ∀ g, (part C H g).card ≤ d+1) :
    Yield C H (charge q d) := by
  intro g
  specialize h g
  specialize hh g
  unfold block at h
  have hn : 2*(q:ℝ)+3 ≤ (↑((part C univ g).card-1:ℕ):ℝ) := by
    exact_mod_cast (show 2*q+3 ≤ (part C univ g).card-1 by omega)
  have hb : 2*(q:ℝ) ≤ (cap C H g:ℝ)+d := by
    exact_mod_cast (show 2*q ≤ cap C H g+d by unfold cap; omega)
  have hd' : (d:ℝ)+1 ≤ 2*q := by exact_mod_cast hd
  have ht : 1 ≤ tested q d ∧ tested q d ≤ 2*q ∧ tested q d ≤ 2*(cap C H g:ℝ) := by
    unfold tested
    split
    · rename_i hd₂
      have hh' : (d:ℝ)+1 ≤ q := by exact_mod_cast hd₂
      exact ⟨by linarith only [hh',(Nat.cast_nonneg d : (0:ℝ) ≤ d)],le_rfl,by linarith only [hb,hh']⟩
    rename_i hd₂
    have hh' : (q:ℝ) ≤ d := by exact_mod_cast le_of_not_gt hd₂
    exact ⟨by linarith only [hd'],by linarith only [hh'],by linarith only [hb]⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht
  have hp := premium_floor h₁ (h₂.trans (le_trans (le_add_of_nonneg_right (by norm_num)) hn)) h₃
  unfold charge
  linarith only [hp,Real.sqrt_le_sqrt h₂,hn]

end QGCT.Gap.Slices.Cut.Rows
