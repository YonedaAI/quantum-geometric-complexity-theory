module

public import QGCT.Catalog.SATWords

/-!
# Equality tests across a prescribed middle cut of the SAT words

These tests exist at every sufficiently large exact length. The short
padding needed for the congruence changes the exponent by a constant.
Longer padding allows many separate cuts in the same test.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

variable {t : ℕ}

def first (p t : ℕ) (i : Name d) := head i ++ (middle p).take t
def last (p t : ℕ) (j : Name d) := (middle p).drop t ++ tail j

theorem first_length (ht : t ≤ 11*p) (i : Name d) :
    (first p t i).length = 8*d + 19 + t := by
  simp [first,min_eq_left ht]

theorem last_length (ht : t ≤ 11*p) (j : Name d) :
    (last p t j).length = span d p - (8*d+19+t) := by
  simp [last,span]
  omega

theorem join (p t : ℕ) (i j : Name d) : first p t i ++ last p t j = sample p i j := by
  unfold first last sample
  rw [← List.append_assoc, List.append_assoc (head i) ((middle p).take t), List.take_append_drop]

def Table (L : Set (List Bool)) (d p : ℕ) :=
  ∀ i j : Name d, sample p i j ∈ L ↔ i ≠ j

theorem Table.cut {L : Set (List Bool)} (h : Table L d p) (t : ℕ) (i j : Name d) :
    first p t i ++ last p t j ∈ L ↔ i ≠ j := by
  rw [join]
  exact h i j

theorem sat_table (d p : ℕ) : Table sat.language d p := sample_sat _

theorem matches_table {i : ℕ} (h : Matches sat m i) (hl : span d p ≤ m) :
    Table (Uniform.Search.base i) d p := by
  intro a z
  exact (h _ ((sample_length _ a z).le.trans hl)).trans (sample_sat _ _ _)

theorem exact_length (hm : 203 ≤ m) :
    ∃ d p, span d p = m ∧ p ≤ 15 ∧ m ≤ 16*d+203 := by
  let p := (3*(m-38))%16
  let d := (m-38-11*p)/16
  refine ⟨d,p,?_⟩
  unfold span d p
  omega

theorem many_cuts (hm : 427 ≤ m) :
    ∃ d p, span d p = m ∧ m ≤ 32*d+427 ∧ m ≤ 22*p := by
  obtain ⟨d,p,he,hp,hd⟩ := exact_length (show 203 ≤ m by omega)
  let k := (m-22*p+351)/352
  refine ⟨d-11*k,p+16*k,?_⟩
  unfold span at he ⊢
  unfold k
  omega

end QGCT.Catalog.Split
