module

public import QGCT.Gap.SevenExact

/-!
# Seven inputs are necessary and sufficient

The first possible self-dual singleton batch saving occurs on
seven inputs. Already at that arity two outputs that agree on an
entire maximizing chain have different optimal two-row prices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Seven

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube

theorem pair :
    SelfDual (negParity 7) ∧ SelfDual low ∧ UsesEveryBit (negParity 7) ∧ UsesEveryBit low ∧
    (∀ k ≤ 7, negParity 7 (prefixOnes 7 k) = low (prefixOnes 7 k)) ∧
    decrease (panel {negParity 7}) = 4 ∧ decrease (panel {low}) = 4 ∧
    profileCost 2 {negParity 7} = 3 ∧ profileCost 2 {low} = 3 ∧
    invariantCost 2 {negParity 7} 2 = 6 ∧ invariantCost 2 {low} 2 = 5 ∧
    invariantRate 2 {low} = 5/2 ∧ 13/5 ≤ invariantRate 2 {negParity 7} :=
  ⟨high_dual,low_dual,path_uses high_path,path_uses low_path,
    fun k hk => (high_path k hk).trans (low_path k hk).symm,
    path_decrease high_path,path_decrease low_path,high_one,low_one,high_two,
    by rw [low_batch]; decide,low_rate,high_rate⟩

theorem first_saving :
    IsLeast {n : ℕ | ∃ f : BooleanFunction n, SelfDual f ∧
      invariantRate 2 {f} < profileCost 2 {f}} 7 := by
  constructor
  · exact ⟨low,low_dual,by rw [low_rate,low_one]; norm_num⟩
  rintro n ⟨f,hf,h⟩
  by_contra! hn
  exact h.ne (selfdual_small hn hf).1

theorem first_batch :
    IsLeast {n : ℕ | ∃ (f : BooleanFunction n) (N : ℕ), SelfDual f ∧
      invariantCost 2 {f} N < N * profileCost 2 {f}} 7 := by
  constructor
  · exact ⟨low,2,low_dual,by rw [low_batch,low_one]; decide⟩
  rintro n ⟨f,N,hf,h⟩
  by_contra! hn
  exact h.ne ((selfdual_small hn hf).2 N)

theorem first_split :
    IsLeast {n : ℕ | ∃ f g : BooleanFunction n, SelfDual f ∧ SelfDual g ∧
      decrease (panel {f}) = decrease (panel {g}) ∧
      invariantRate 2 {f} < invariantRate 2 {g}} 7 := by
  constructor
  · refine ⟨low,negParity 7,low_dual,high_dual,
      (path_decrease low_path).trans (path_decrease high_path).symm,?_⟩
    rw [low_rate]
    linarith only [high_rate]
  rintro n ⟨f,g,hf,hg,he,h⟩
  by_contra! hn
  rw [(selfdual_small hn hf).1,(selfdual_small hn hg).1,two_row_single,two_row_single,
    ite_eq_left hf,ite_eq_left hg,inversions,inversions,he] at h
  exact (lt_irrefl _ h)

theorem first_height :
    IsLeast {h : ℕ | ∃ (n : ℕ) (S : Pool n), DualPool S ∧ decrease (panel S) = h ∧
      invariantRate 2 S < profileCost 2 S} 4 := by
  constructor
  · have hs : DualPool {low} := by rintro _ ⟨⟩; exact low_dual
    exact ⟨_,{low},hs,path_decrease low_path,by rw [low_rate,low_one]; norm_num⟩
  rintro h ⟨n,S,hs,he,ht⟩
  by_contra! hh
  exact ht.ne (small_height_rate hs (by omega))

end QGCT.Gap.Slices.Seven
