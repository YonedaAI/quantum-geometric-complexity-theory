module

public import QGCT.Gap.SevenHigh

/-!
# An arity and decrease threshold for self-dual savings

A scalar Boolean function on n inputs has decrease at most
ceil(n/2). At decrease at most three the inversion price is
already integral. Thus self-dual singletons have no two-row
batch savings until at least seven inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S : Pool n} {f : BooleanFunction n}

theorem scalar_decrease_le (f : BooleanFunction n) :
    decrease (panel {f}) ≤ (n+1)/2 := by
  let r := fun x => (BitString.weight x + (!(f x)).toNat)/2
  apply decrease_le_of_descentRank (rank := r)
  · constructor
    · intro x y h
      change x ≤ y at h
      by_cases he : x = y
      · exact he ▸ le_rfl
      have hw := BitString.monotone_weight h
      have hu : BitString.weight x ≠ BitString.weight y :=
        fun hh => he (BitString.eq_of_le_of_weight_eq h hh)
      unfold r
      have := Bool.toNat_le (!(f x))
      omega
    intro x y h he
    apply panel_le.mpr
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    intro hx
    apply Bool.eq_true_of_not_eq_false
    intro hy
    change x ≤ y at h
    have hw := BitString.monotone_weight h
    have hu : BitString.weight x ≠ BitString.weight y := by
      intro hh
      rw [BitString.eq_of_le_of_weight_eq h hh,hy] at hx
      contradiction
    simp only [r,hx,hy,Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] at he
    omega
  intro x
  exact Nat.div_le_div_right (Nat.add_le_add (BitString.weight_le_length x) (Bool.toNat_le _))

theorem small_height_rate (hs : DualPool S) (hh : decrease (panel S) ≤ 3) :
    invariantRate 2 S = profileCost 2 S := by
  apply le_antisymm (invariantRate_le _ _)
  rw [dual_exact hs,inversions]
  apply le_trans _ (asymmetry_lower S)
  rw [inversion_rate_formula (S := S) rfl,asymmetry,ite_eq_left hs]
  generalize decrease (panel S) = h at *
  rw [Nat.cast_zero,add_zero,le_div_iff₀ (Nat.cast_pos.mpr (slots_pos h))]
  exact_mod_cast (show Nat.clog 2 (h+1)*slots h ≤ level h*slots h+excess h by
    interval_cases h <;> decide)

theorem small_height_batch (hs : DualPool S) (hh : decrease (panel S) ≤ 3) (N : ℕ) :
    invariantCost 2 S N = N*profileCost 2 S := by
  apply le_antisymm (cost_le ((starting_run 2 S).smul N))
  have ht := invariantCost_lower 2 S N
  rw [small_height_rate hs hh] at ht
  exact_mod_cast ht

theorem selfdual_small (hn : n < 7) (hf : SelfDual f) :
    invariantRate 2 {f} = profileCost 2 {f} ∧
    ∀ N, invariantCost 2 {f} N = N*profileCost 2 {f} := by
  have hs : DualPool {f} := fun g hg => (Set.mem_singleton_iff.mp hg).symm ▸ hf
  have hh := scalar_decrease_le f
  exact ⟨small_height_rate hs (by omega),small_height_batch hs (by omega)⟩

end QGCT.Gap.Slices
