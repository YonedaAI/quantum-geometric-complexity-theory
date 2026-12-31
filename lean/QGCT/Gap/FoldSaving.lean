module

public import QGCT.Gap.FoldExchange

/-!
# A universal n-copy saving for self-dual pools with rank slack

At ordinary two-row cost k and decrease h, every self-dual pool
with h+3 ≤ 2^k saves at least one gate on n copies. This includes
all self-dual pools of decrease four and five.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Folds

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k D : ℕ} {r : BitString n → ℕ} {S : Pool n}

theorem union_ready (hn : 0 < n) (r : BitString n → ℕ) (hs : DualPool S) :
    Run (invariantRules n 2) {⋃ i, prepared r i} {S} 0 := by
  apply ready hs
  · intro f hf
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
    exact prepared_dual _ _ _ hi
  · intro f hf
    exact Set.mem_iUnion.mpr ⟨⟨0,hn⟩,Set.mem_insert_of_mem _ (full_inputs _ hf)⟩
  intro i
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_insert _ _⟩

theorem Symmetric.save (hr : Symmetric r (2*D+1)) (hn : 0 < n) (hs : DualPool S)
    (hf : RankFits r S) (hk : D+1 < 2^k) :
    invariantCost 2 S n + 1 ≤ n*(k+1) :=
  saved hn (fun _ => Set.subset_insert _ _)
    (fun i => hr.half_sym.prepare i hk) (hr.finish ⟨0,hn⟩ hs hf) (union_ready hn _ hs)

theorem symmetric_exists (i : Fin n) (hs : DualPool S) (he : decrease (panel S) ≤ D) :
    ∃ r, Symmetric r D ∧ RankFits r S := by
  let t := decreaseTo (panel S)
  have ht := isDescentRank_decreaseTo (panel S)
  have hm : Monotone t := fun _ _ h => ht.monotone h
  have hb (x) : t x ≤ D := (decreaseTo_le_decrease _ x).trans he
  have hf : RankFits t S := fun _ _ h hu => panel_le.mp (ht.preserves_eq h hu)
  exact ⟨_,⟨symRank_mono D hm i,symRank_sum hb i⟩,symRank_fits hs hm hb hf i⟩

theorem save (hn : 0 < n) (hs : DualPool S) (hk : decrease (panel S)+3 ≤ 2^k) :
    invariantCost 2 S n + 1 ≤ n*k := by
  cases k with
  | zero => rw [pow_zero] at hk; omega
  | succ k =>
    rw [pow_succ] at hk
    let D := 2^k-2
    have he : decrease (panel S) ≤ 2*D+1 := by unfold D; omega
    obtain ⟨r,hr,hf⟩ := symmetric_exists ⟨0,hn⟩ hs he
    exact hr.save hn hs hf (by unfold D; omega)

theorem save_rate (hn : 0 < n) (hs : DualPool S) (hk : decrease (panel S)+3 ≤ 2^k) :
    invariantRate 2 S ≤ k-1/(n:ℝ) := by
  have hh := invariantCost_lower 2 S n
  have hu : (invariantCost 2 S n:ℝ)+1 ≤ n*(k:ℝ) := by exact_mod_cast save hn hs hk
  rw [le_sub_iff_add_le,← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn),mul_add,
    mul_div_cancel₀ _ (by positivity)]
  exact (add_le_add_left hh 1).trans hu

theorem four_five (hn : 0 < n) (hs : DualPool S)
    (hh : decrease (panel S) = 4 ∨ decrease (panel S) = 5) :
    profileCost 2 S = 3 ∧ invariantCost 2 S n + 1 ≤ n*3 ∧ invariantRate 2 S ≤ 3-1/(n:ℝ) := by
  have hk : decrease (panel S)+3 ≤ 2^3 := by omega
  refine ⟨?_,save hn hs hk,by simpa using save_rate hn hs hk⟩
  rw [dual_exact hs,inversions]
  rcases hh with hh | hh <;> rw [hh] <;> decide

end QGCT.Gap.Slices.Folds
