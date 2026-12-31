module

public import QGCT.Quantum.UniversalSparse

/-!
# Small supports force many buckets with one changed operand
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open scoped Classical

variable {n m k s d : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def singles (f : Stubs X → Y) (S : Finset X) :=
  univ.filter fun y => ((incident S).filter fun i => f i = y).card = 1

omit [DecidableEq X] [Fintype X] in
lemma count_hits (f : Stubs X → Y) (S : Finset X) :
    2*((incident S).image f).card ≤ 8*S.card + (singles f S).card := by
  let R := incident S
  let c (y) := (R.filter fun i => f i = y).card
  have hh (y : Y) :
      2*(if y ∈ R.image f then 1 else 0) ≤ c y + (if c y = 1 then 1 else 0) := by
    split
    · rename_i hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have hp : 0 < c (f i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
      split <;> omega
    exact Nat.zero_le _
  have he : ∑ y, c y = R.card := by
    simpa [c] using sum_fiberwise R f (fun _ => (1:ℕ))
  have hs := sum_le_sum (s:=univ) fun y _ => hh y
  rw [← mul_sum,sum_add_distrib,he,← card_filter,← card_filter] at hs
  have hf : (univ.filter fun y => y ∈ R.image f) = R.image f := by ext; simp
  rw [hf] at hs
  rw [← incident_card]
  exact hs

omit [DecidableEq X] in
lemma Expands.many {f : Stubs X → Y} (h : Expands f) (S : Finset X)
    (hs : 0 < S.card) (hd : 2000*S.card ≤ Fintype.card X) : S.card ≤ (singles f S).card := by
  have ht := h S hs hd
  have hu := count_hits f S
  omega


end QGCT.Quantum.Universal
