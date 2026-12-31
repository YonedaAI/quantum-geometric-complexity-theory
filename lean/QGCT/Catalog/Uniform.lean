module

public import QGCT.Catalog.Cover

/-!
# One address space for all gate budgets

A single pass through programs of length at most `R` works simultaneously
for all thresholds `r ≤ R`. Below the length of a decoded program its address
returns only input projections. At and above that length the same address
returns the full pool of that program.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

variable {R : ℕ}

/-- A common index space at all thresholds. -/
def uniform (m R r : ℕ) (i : Fin (2 ^ bits m R)) : Pool m :=
  if (decode m R i).size ≤ r then covers m R i else inputs m

theorem filtered_iff (h : r ≤ R) (S : Pool m) :
    poolCost S ≤ r ↔ ∃ i, (decode m R i).size ≤ r ∧ S ⊆ covers m R i := by
  constructor
  · intro hs
    obtain ⟨p,hp⟩ := poolCost_spec S
    let e : Entry m R := ⟨_, hs.trans h, p⟩
    refine ⟨encode e, ?_, ?_⟩
    · rw [decode_encode]
      exact hs
    · rw [covers_encode]
      exact hp
  · rintro ⟨i,hi,hp⟩
    exact (poolCost_le (decode m R i).program hp).trans hi

theorem uniform_mono (m R : ℕ) (i : Fin (2 ^ bits m R)) :
    Monotone (fun r => uniform m R r i) := by
  intro a b hab
  dsimp only [uniform]
  by_cases h : (decode m R i).size ≤ a
  · rw [ite_eq_left h, ite_eq_left (h.trans hab)]
  rw [ite_eq_right h]
  split
  · exact inputs_subset_available _
  exact Set.Subset.refl _

theorem uniform_program (m R r : ℕ) (i : Fin (2 ^ bits m R)) :
    ∃ k ≤ r, ∃ p : Program signature m k, uniform m R r i = available interpretation p := by
  unfold uniform
  split
  · rename_i h
    exact ⟨_, h, (decode m R i).program, rfl⟩
  refine ⟨0, Nat.zero_le _, .empty, Set.Subset.antisymm (inputs_subset_available _) ?_⟩
  rintro _ ⟨(_|j),rfl⟩
  · exact ⟨_,rfl⟩
  exact Fin.elim0 j

theorem uniform_iff (h : r ≤ R) (S : Pool m) :
    poolCost S ≤ r ↔ ∃ i, S ⊆ uniform m R r i := by
  constructor
  · intro hs
    obtain ⟨i,hi,hp⟩ := (filtered_iff h S).mp hs
    exact ⟨i, by rw [uniform, ite_eq_left hi]; exact hp⟩
  · rintro ⟨i,hi⟩
    obtain ⟨k,hk,p,hp⟩ := uniform_program m R r i
    exact (poolCost_le p (hp ▸ hi)).trans hk

theorem threshold_iff (a : Fin R) (S : Pool m) :
    (¬ a.val < min (poolCost S) R) ↔ ∃ i, S ⊆ uniform m R a.val i := by
  rw [← uniform_iff a.isLt.le S]
  omega

end QGCT.Catalog
