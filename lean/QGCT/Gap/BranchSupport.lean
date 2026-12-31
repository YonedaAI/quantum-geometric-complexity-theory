module

public import QGCT.Gap.BranchRate

/-!
# The terminal charge from essential coordinates

Boolean maps depending only on Hamming weight use every
coordinate as soon as there is a single transition between
consecutive Hamming layers. This supplies the terminal value
for the restriction recurrence.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n N k : ℕ} {r s : ℝ} {S : Pool n} {f : BooleanFunction n}

theorem Lower.mono (h : Lower S s) (hr : r ≤ s) : Lower S r :=
  fun N hp => (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)).trans (h N hp)

theorem Lower.zero (S : Pool n) : Lower S 0 := by
  intro N _
  simp

theorem coverage_bin (S : Pool n) (N : ℕ) : N*(covered S).card ≤ binCost S N := by
  have hr := bin_spec S N
  suffices ∀ (A B : Multiset (Pool n)) (c : ℕ), Run (binRules n) A B c →
      (B.map (fun T => (covered T).card)).sum ≤
        (A.map (fun T => (covered T).card)).sum + c by
    have he : covered (∅ : Pool n) = ∅ :=
      eq_empty_of_forall_notMem fun _ h => by simp [mem_covered] at h
    simpa [Multiset.map_nsmul,Multiset.sum_nsmul,he] using this _ _ _ hr
  intro A B c h
  induction h with
  | refl => simp
  | cons m hm Z _ ih =>
    let p := fun T : Pool n => (covered T).card
    have hstep : (m.give.map p).sum ≤ (m.take.map p).sum + m.cost := by
      rcases (mem_weightedRules binary _).mp hm with rfl | ⟨U,V,hv,rfl⟩ |
        ⟨U,V,rfl⟩ | ⟨U,o,v,hv,rfl⟩
      · simp [seed,p]
      · simpa [Batch.discard,p] using card_le_card (covered_mono hv)
      · simpa [exchange,p] using covered_submod U V
      simp only [weightedGate,Multiset.map_singleton,Multiset.sum_singleton,p]
      cases o with
      | const a => exact constant_step U a
      | not => exact unary_step (hv 0) (fun i => uses_neg)
      | and => exact binary_step (hv 0) (hv 1) (fun i => uses_binary Bool.and)
      | or => exact binary_step (hv 0) (hv 1) (fun i => uses_binary Bool.or)
    simp only [Multiset.map_add,Multiset.sum_add] at ih ⊢
    unfold p at hstep
    omega

theorem Lower.uses (h : ∀ i, Uses f i) : Lower {f} ((n:ℝ)-1) := by
  have he : support f = univ := eq_univ_of_forall (fun i => mem_support.mpr (h i))
  have hh := support_le (Set.mem_singleton f)
  rw [he,card_univ,Fintype.card_fin] at hh
  have hv : (n:ℝ)-1 ≤ (covered {f}).card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ (covered {f}).card+1 by omega)
  intro N _
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans (by
    exact_mod_cast coverage_bin {f} N)

theorem weight_uses (hk : k < n) (f : BooleanFunction n)
    (h : ∀ x y, BitString.weight x = k → BitString.weight y = k+1 → f y ≠ f x)
    (i : Fin n) : Uses f i := by
  have ht : k ≤ (univ.erase i).card := by simp; omega
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq ht
  let x : BitString n := fun j => decide (j ∈ U)
  have hx : x i = false := by
    simp [x,show i ∉ U from fun hi => notMem_erase _ _ (hu hi)]
  have hh : BitString.weight x = k := by simpa [BitString.weight,x] using hc
  refine ⟨x,h _ _ hh ?_⟩
  rw [hx,Bool.not_false,BitString.weight_update_true hx,hh]

theorem threshold_support (hk : 0 < k) (hn : k ≤ n) :
    Lower {Cslib.threshold n k} ((n:ℝ)-1) := by
  apply Lower.uses
  apply weight_uses (k := k-1) (by omega)
  intro x y hx hy
  simp [Cslib.threshold,hx,hy,Nat.sub_add_cancel hk,show ¬k ≤ k-1 by omega]

end QGCT.Gap.Slices.Branch
