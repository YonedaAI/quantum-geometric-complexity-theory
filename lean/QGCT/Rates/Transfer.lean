module

public import QGCT.Rates.Advance
public import QGCT.Comparison.Powers

/-!
# The affine observation test

A relation mixing any finite collection of positive slopes and
nonnegative shifts originally looks weaker than a recurrence. For
comparison observations it implies a homogeneous linear recurrence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter QGCT.Jets
open scoped Topology Classical

namespace QGCT.Rates


open Jets.Index

def Free (u : ℕ → ℝ) :=
  ∀ (D : ℕ) (q : Rule), Relation q (block D u) → q = 0

theorem Free.no_rule {u : ℕ → ℝ} (hf : Free u) : ¬Indexed u := by
  rintro ⟨q,hq,h⟩
  apply hq
  apply hf 0
  have hb : block 0 u = shifts u := by
    funext n i
    simp [block,rate,offset,shifts]
  rw [hb]
  exact h

end QGCT.Rates

open QGCT.Rates

open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral QGCT.Jets
open scoped Topology

namespace QGCT.Comparison


theorem primitive : Primitive (fun k => frequency (k+1)) := by
  constructor
  · intro k
    simpa using (ordered (Nat.succ_pos k))
  intro k l a b ha hb he
  obtain ⟨hk,hb'⟩ := distinct_powers (Nat.succ_pos _) ha hb he
  exact ⟨Nat.succ.inj hk,hb'⟩

theorem Decides.affine {i : ℕ} {A : Set Word} (hi : Decides i A) (s : Bool) :
    ¬Easy s A ↔ Rates.Free (correlation s i) := by
  constructor
  · intro hn
    rw [raw]
    exact fun D => mixed_free D (law s i) primitive (hi.support hn) freq_zero
  intro hf he
  exact hf.no_rule (indexed_iff.2 ((hi.recurrence s).2.mp he))

theorem cycle_affine (C : Cycle) {i : ℕ} (hi : Decides i C.verifier.language) :
    P encBits ≠ NP encBits ↔ Rates.Free (correlation false i) :=
  (not_congr C.easy_iff.symm).trans (hi.affine false)

end QGCT.Comparison
