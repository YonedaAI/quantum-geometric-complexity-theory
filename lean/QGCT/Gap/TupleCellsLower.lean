module

public import QGCT.Gap.TupleCellsDead

/-!
# A near-additive lower bound for equal transitive partitions

On one address slice one cell realizes the original value,
one realizes its complement and all remaining cells are
dead. All the dead cells are paid outputs.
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


theorem uses (f : BooleanFunction n) (w : BitString k) (i : Fin k) :
    Support.Uses (cell f w) (Fin.natAdd n i) := by
  let x : BitString n := fun _ => false
  obtain ⟨y,hy,hu⟩ := one f x w
  refine ⟨Fin.append x y,?_⟩
  rw [Fin.append_right,← Fin.append_update_right]
  intro h
  have he := hu _ (h.trans hy)
  have hh := congrFun he i
  simp at hh

theorem paid (f : BooleanFunction n) (hk : 2 ≤ k) : Disjoint (cells f k) (inputs _) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w,rfl⟩ ⟨j,he⟩
  change (fun z : BitString (n+k) => z j) = cell f w at he
  have hu (i : Fin k) : j = Fin.natAdd n i :=
    Support.input_coord (by rw [he]; exact uses f w i)
  have h₁ := congrArg Fin.val (hu ⟨0,by omega⟩)
  have h₂ := congrArg Fin.val (hu ⟨1,by omega⟩)
  change j.val = n+0 at h₁
  change j.val = n+1 at h₂
  omega

def outside (f : BooleanFunction n) (k : ℕ) : Pool (n+k) :=
  cells f k \ {cell f (fun _ : Fin k => false), cell f (fun _ : Fin k => true)}

def fix (n k : ℕ) (x : BitString n) : BitString (n+k) := Fin.append x (fun _ => true)

theorem simple (n k : ℕ) : Cut.Simple (fix n k) := Bundle.simple _ _

theorem section_false (f : BooleanFunction n) (hk : 0 < k) :
    cell f (fun _ : Fin k => false) ∘ fix n k = f := by
  have he : flip true (fun _ : Fin k => false) = fun _ => true := by funext; rfl
  have hh := section_eq f (fun _ : Fin k => false) hk
  rwa [he] at hh

theorem inactive (f : BooleanFunction n) (k : ℕ) :
    ∀ g ∈ outside f k, ¬ Cut.Live (fix n k) g := by
  rintro _ ⟨⟨w,rfl⟩,hn⟩
  apply Cut.constant (a:=false)
  funext x
  apply Bool.not_eq_true _ |>.mp
  intro h
  have hh := (accepts f x (fun _ => true) w).mp h
  apply hn
  have hw : w = flip (f x) (fun _ => true) :=
    (flip_self (f x) w).symm.trans (congrArg _ hh.symm)
  rw [hw]
  cases f x
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact Set.mem_insert _ _

theorem outsiders (f : BooleanFunction n) (k : ℕ) :
    2^k-2 ≤ (outside f k).ncard := by
  let U := ({cell f (fun _ : Fin k => false),cell f (fun _ : Fin k => true)} : Pool (n+k))
  have hs : cells f k ⊆ outside f k ∪ U := by
    intro y hy
    by_cases h : y ∈ U
    · exact Or.inr h
    exact Or.inl ⟨hy,h⟩
  have hu : U.ncard ≤ 2 := by
    apply (Set.ncard_insert_le _ _).trans
    rw [Set.ncard_singleton]
  have hh := (Set.ncard_mono hs).trans (Set.ncard_union_le _ _)
  rw [size] at hh
  omega

theorem lower (hf : ¬ Static f) (hk : 2 ≤ k) (N : ℕ) :
    batchCost {f} N + N*(2^k-2) ≤ batchCost (cells f k) N := by
  have he := section_false f (show 0 < k by omega)
  have hv : {f} ⊆ Cut.project (fix n k) (cells f k) := by
    apply Set.singleton_subset_iff.mpr
    exact ⟨_,Set.mem_range_self _,fun ⟨b,hb⟩ => hf ⟨b,he.symm.trans hb⟩,he⟩
  have hc := dead_batch (simple n k) (inactive f k) ((paid f hk).mono_left Set.sdiff_subset)
    Set.sdiff_subset hv N
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (outsiders f k)) _).trans hc

theorem cost_lower (hf : ¬ Static f) (hk : 2 ≤ k) :
    poolCost {f} + (2^k-2) ≤ poolCost (cells f k) := by
  simpa only [batchCost_one,one_mul] using lower hf hk 1

theorem price_lower (hf : ¬ Static f) (hk : 2 ≤ k) :
    maximumPrice {f} + (2^k-2:ℕ) ≤ maximumPrice (cells f k) := by
  apply le_of_tendsto_of_tendsto ((average_tendsto_price _).add tendsto_const_nhds)
    (average_tendsto_price _)
  filter_upwards [Filter.eventually_gt_atTop 0] with N hn
  change (batchCost {f} N:ℝ)/N + _ ≤ (batchCost (cells f k) N:ℝ)/N
  rw [add_comm,add_div_eq_mul_add_div _ _ (Nat.cast_pos.mpr hn).ne',mul_comm,add_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast lower hf hk N) (Nat.cast_nonneg _)

end Cells

end QGCT.Gap.Tuple