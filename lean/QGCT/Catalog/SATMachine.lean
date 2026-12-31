module

public import QGCT.Catalog.SATProduct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic

/-!
# A time–space bound at every length of the fixed SAT table

This refines the sequential-input argument formalized in CSLib
Frontier's SATCrossingSequence. We charge the address bits at every
internal cut, including cuts where only a prefix or suffix can vary.
For this lower bound a machine needs to be correct only at one length.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

variable {L : Set (List Bool)}

/-- Actual Boolean decider semantics on one length, with no uniformity across lengths. -/
def Slice (M : MultiTapeTM k Bool Q) (L : Set (List Bool)) (m T S : ℕ) :=
  ∀ x : List Bool, x.length = m → M.ComputesInTimeAndSpace x [MultiTapeTM.indicator L x] T S

theorem Slice.panel (H : Slice M L m T S) (ht : Table L d p) (he : span d p = m)
    (i j : Name d) :
    M.ComputesInTimeAndSpace (sample p i j) [decide (i ≠ j)] T S := by
  simpa [MultiTapeTM.indicator,ht i j] using H _ ((sample_length p i j).trans he)

theorem Slice.rejects (H : Slice M L m T S) (ht : Table L d p) (he : span d p = m) :
    Rejects M p T S (univ : Finset (Name d)) := by
  constructor
  · intro i _
    simpa using H.panel ht he i i
  intro i _ j _ hij _
  by_contra hn
  have hx := (H.panel ht he i j).1.unique hij
  simp [hn] at hx

variable [Finite Q]

theorem Slice.product (H : Slice M L m T S)
    (ht : ∀ d p, span d p = m → Table L d p) :
    (m-219)^2 ≤ 32 * (costBits k Q T S * T) := by
  by_cases hm : 203 ≤ m
  · obtain ⟨d,p,he,_,hd⟩ := exact_length hm
    have hu := (H.rejects (ht d p he) he).square
      (h := d) (by simp [Name])
    exact (Nat.pow_le_pow_left (by omega : m-219 ≤ 16*(d-1)) 2).trans hu
  simp [Nat.sub_eq_zero_of_le (by omega : m ≤ 219)]

theorem match_product {i : ℕ} (h : Matches sat m i)
    (H : Slice M (Uniform.Search.base i) m T S) :
    (m-219)^2 ≤ 32 * (costBits k Q T S * T) :=
  H.product (fun _ _ he => matches_table h he.le)

theorem sat_product (H : Slice M sat.language m T S) :
    (m-219)^2 ≤ 32 * (costBits k Q T S * T) :=
  H.product (fun d p _ => sat_table d p)

theorem sat_time_space {t s : ℕ → ℕ}
    (H : ∀ x : List Bool, M.ComputesInTimeAndSpace x
      [MultiTapeTM.indicator sat.language x] (t x.length) (s x.length)) (m : ℕ) :
    (m-219)^2 ≤ 32 * (snapshotBitBudget k Q (min (s m) (k*(t m+1))) * t m) := by
  apply sat_product (M := M)
  intro x hx
  simpa only [hx] using H x

end QGCT.Catalog.Split
