module

public import QGCT.Gap.TupleSquareLabels

/-!
# Square root excess for balanced partitions

Each usable initially free helper is an address projection.
The charge is uniform in the number of data coordinates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {V : Table (n+k) k}


theorem Regular.eligible (h : Regular V) (hk : 2 ≤ k) :
    Square.Eligible (Set.range V) (allowed V) where
  separated := Set.disjoint_left.mpr fun _ hx hh => hh (Or.inl hx)
  varies := by
    rintro _ ⟨w,rfl⟩ b
    obtain ⟨y,hy⟩ := h.row hk w (fun _ => true) b
    exact ⟨_,hy⟩
  crosses := by
    rintro _ ⟨w,rfl⟩ g hg hn b
    rw [allowed,Set.notMem_compl_iff] at hg
    rcases hg with ⟨a,rfl⟩|⟨i,rfl⟩
    · exact h.opposites (fun he => hn (congrArg V he)) b
    obtain ⟨y,hy⟩ := h.row hk w (fun _ => !b) b
    exact ⟨_,hy,Fin.append_left _ _ _⟩
  common := by
    rintro _ ⟨w,rfl⟩ g hg _
    rw [allowed,Set.notMem_compl_iff] at hg
    rcases hg with ⟨a,rfl⟩|⟨i,rfl⟩
    · obtain ⟨t,ht,hu⟩ := third hk w a
      obtain ⟨y,hy⟩ := (h.balanced (fun _ => true) t).exists
      exact ⟨_,h.different ht hy,h.different hu hy⟩
    obtain ⟨y,hy⟩ := h.row hk w (fun _ => false) false
    exact ⟨_,hy,Fin.append_left _ _ _⟩

theorem Regular.price_root (h : Regular V) (hk : 2 ≤ k) :
    4*(2:ℝ)^k + 2*Nat.sqrt (2*2^k) ≤ 4*(maximumPrice (Set.range V) + k) + 1 := by
  have he := h.eligible hk
  have hh := Square.root h.paid he.separated he.certifies (seed_count V)
  rwa [h.card,Nat.cast_pow,Nat.cast_ofNat] at hh

theorem Regular.cost_root (h : Regular V) (hk : 2 ≤ k) :
    2^k + Nat.sqrt (2*2^k) ≤ poolCost (Set.range V) + k := by
  have he := h.eligible hk
  have hh := Square.ordinary h.paid he.separated he.certifies (seed_count V)
  rwa [h.card] at hh

theorem Regular.batch_root (h : Regular V) (hk : 2 ≤ k) (r N : ℕ) :
    N*((2*r+1)*2^k + min (r^2) (2*2^k)) ≤ (batchCost (Set.range V) N + N*k)*(2*r+1) := by
  have he := h.eligible hk
  have hh := Square.all_batches h.paid he.separated he.certifies (seed_count V) r N
  rwa [h.card] at hh

end Cells

end QGCT.Gap.Tuple