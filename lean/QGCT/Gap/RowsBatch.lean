module

public import QGCT.Gap.RowsBatchPivot

/-!
# A common integral estimate for every number of simultaneous copies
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

theorem Enough.batch_round (h : Enough C q) (hd : d < 2*q)
    (hf : ∀ H M, EvenCount C H (d+1) → Safe C H z → Clean C H z M → Fund (test M) N r)
    (hj : Boundary C H d J) (hz : Safe C H z) (hc : Clean C H z M) :
    Fund (test M) N (r + J.card*(((k:ℝ)-1)*pay N q d)) := by
  induction J using Finset.induction_on generalizing H M with
  | empty =>
    have he : EvenCount C H (d+1) := by simpa [EvenCount,Boundary] using hj
    simpa using hf H M he hz hc
  | @insert g J hg ih =>
    have hh : ∀ i, (part C H i).card ≤ d+1 := by
      intro i
      rw [hj]; split <;> omega
    have hs := h.room fun i => (hh i).trans hd
    obtain ⟨u,hu,hu'⟩ := hs.exists_fresh z g
    have hp := h.batch_pivot hh hd hz (mem_fresh.mp hu).1 hu'
      (fun _ hM => ih (hj.next hg hu) (hz.keep hu') hM) hc
    rw [card_insert_of_notMem hg,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact hp

def total (N m k q : ℕ) : ℝ :=
  N*((residue m k q:ℝ)-1)+k*((k:ℝ)-1)*(∑ j ∈ range (2*q), pay N q j)

def remaining (N m k q d : ℕ) : ℝ :=
  total N m k q - k*((k:ℝ)-1)*(∑ j ∈ range d, pay N q j)

theorem remaining_next (N m k q d : ℕ) :
    remaining N m k q d = remaining N m k q (d+1) + k*(((k:ℝ)-1)*pay N q d) := by
  unfold remaining
  rw [sum_range_succ]
  ring

theorem Enough.batch_rounds (h : Enough C q) (hp : 0 < residue m k q) (hd : d ≤ 2*q)
    (he : EvenCount C H d) (hz : Safe C H z) (hc : Clean C H z M) (N : ℕ) :
    Fund (test M) N (remaining N m k q d) := by
  induction hd using Nat.decreasingInduction generalizing H M with
  | self =>
    have hs := h.room (H := H) (fun i => (he i).le)
    have h' := (tail hs hz hc (by rw [count he]; exact hp)).fund N
    simpa [remaining,total,residue,count he] using h'
  | of_succ d hd ih =>
    have hb : Boundary C H d univ := by simpa [EvenCount,Boundary] using he
    have hh := h.batch_round hd (fun _ _ e s c => ih e s c) hb hz hc
    rw [card_fin] at hh
    rw [remaining_next]
    exact hh

theorem funded (hk : 2 ≤ k) (hm : k*block q ≤ m) (N : ℕ) :
    Fund (directedHamiltonian m) N (total N m k q) := by
  obtain ⟨C,hc⟩ := coloring_at hk hm
  have h : Enough C q := hc
  obtain ⟨z,hz⟩ := h.safe
  have he := h.batch_rounds (M := fun _ => none) (H := ∅) (residue_pos hk hm) (Nat.zero_le _)
    (by simp [EvenCount]) hz (by simp [Clean]) N
  simpa [remaining] using he

end QGCT.Gap.Slices.Cut.Rows
