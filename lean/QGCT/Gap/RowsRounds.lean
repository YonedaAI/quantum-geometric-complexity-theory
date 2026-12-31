module

public import QGCT.Gap.RowsRate

/-!
# Exposing 2q rows per block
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

theorem Enough.round (h : Enough C q) (hd : d < 2*q)
    (hf : ∀ H M, EvenCount C H (d+1) → Safe C H z → Clean C H z M → Score (test M) r)
    (hj : Boundary C H d J) (hz : Safe C H z) (hc : Clean C H z M) :
    Score (test M) (r + J.card*(((k:ℝ)-1)*charge q d)) := by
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
    have hp := pivot hs hz (mem_fresh.mp hu).1 hu' (h.gain hd hh)
      (fun _ hM => ih (hj.next hg hu) (hz.keep hu') hM) hc
    rw [card_insert_of_notMem hg,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact hp

theorem count (h : EvenCount C H d) : H.card = k*d := by
  have he : (∑ g, (part C H g).card) = H.card := by
    simpa [part] using sum_card_fiberwise_eq_card_filter H univ C
  rw [← he]
  simp [h _]

def residue (m k q : ℕ) := (m-k-k*(2*q))*(m-k-1)

theorem residue_pos (hk : 2 ≤ k) (hm : k*block q ≤ m) : 0 < residue m k q := by
  rw [block,Nat.mul_add] at hm
  unfold residue
  exact Nat.mul_pos (by omega) (by omega)

def goal (m k q d : ℕ) : ℝ :=
  (residue m k q:ℝ)-1 + k*((k:ℝ)-1)*((∑ j ∈ range (2*q), charge q j)-
    (∑ j ∈ range d, charge q j))

theorem goal_next (m k q d : ℕ) :
    goal m k q d = goal m k q (d+1) + k*(((k:ℝ)-1)*charge q d) := by
  unfold goal
  rw [sum_range_succ]
  ring

theorem Enough.rounds (h : Enough C q) (hp : 0 < residue m k q) (hd : d ≤ 2*q)
    (he : EvenCount C H d) (hz : Safe C H z) (hc : Clean C H z M) :
    Score (test M) (goal m k q d) := by
  induction hd using Nat.decreasingInduction generalizing H M with
  | self =>
    have hs := h.room (H := H) (fun i => (he i).le)
    have h' := tail hs hz hc (by rw [count he]; exact hp)
    simpa [goal,residue,count he] using h'
  | of_succ d hd ih =>
    have hb : Boundary C H d univ := by simpa [EvenCount,Boundary] using he
    have hh := h.round hd (fun _ _ e s c => ih e s c) hb hz hc
    rw [card_fin] at hh
    rw [goal_next]
    exact hh

theorem Enough.initial (h : Enough C q) (hk : 2 ≤ k) (hm : k*block q ≤ m) :
    Score (directedHamiltonian m) (goal m k q 0) := by
  obtain ⟨z,hz⟩ := h.safe
  exact h.rounds (M := fun _ => none) (H := ∅) (residue_pos hk hm) (Nat.zero_le _)
    (by simp [EvenCount]) hz (by simp [Clean])

end QGCT.Gap.Slices.Cut.Rows
