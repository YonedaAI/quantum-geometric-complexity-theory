module

public import QGCT.Catalog.PivotFirst

/-!
# Matching the quadratic leading constant

Any singleton requiring at least two gates admits at most m²
full implementations with no shared auxiliaries. Conversely every
singleton admits (m−1−2⌈log₂ m⌉)² such implementations for m ≥ 11.
The same lower bound holds for small simultaneous requests.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Pivot

variable {n : ℕ}

theorem cost_value (i : Bool ⊕ Index m) :
    poolCost {Single.value i} ≤ 1 := by
  obtain ⟨_,c,hc,_,hu⟩ := Single.synthesize i 0 .empty (inputs_subset_available _)
  exact (poolCost_le c hu).trans hc

theorem cost_base {f : BooleanFunction m} (hf : f ∈ base m) : poolCost {f} ≤ 1 := by
  rcases hf with hi|⟨b,rfl⟩
  · exact (poolCost_le .empty (Set.singleton_subset_iff.mpr
      (inputs_subset_available _ hi))).trans (by decide)
  exact cost_value (.inl b)

theorem limit {I : Type} [Fintype I] {S : Pool m} {U : I → Pool m}
    (h : Deck.Independent S U) (hn : ¬ S ⊆ base m)
    (he : ∀ i, raw i ∉ S) : Fintype.card I ≤ m^2 := by
  choose a ha using fun i => first (h.full i) (fun hu =>
    hn ((Set.subset_union_left.trans (h.contains i)).trans hu))
  have hin : Function.Injective a := by
    intro i j hij
    by_contra hd
    have hi : raw (a i) ∈ U i ∩ U j := ⟨ha i,hij.symm ▸ ha j⟩
    rw [h.shared _ _ hd] at hi
    exact hi.elim (he _) (Single.noninput (.inr (a i)))
  rw [← index_count]
  exact Fintype.card_le_of_injective a hin

theorem singleton_limit {I : Type} [Fintype I] {f : BooleanFunction m} {U : I → Pool m}
    (h : Deck.Independent {f} U) (hf : 1 < poolCost {f}) : Fintype.card I ≤ m^2 := by
  refine limit h (fun he => (Nat.not_le.mpr hf)
    (cost_base (Set.singleton_subset_iff.mp he))) ?_
  rintro i (rfl : raw i = f)
  exact Nat.not_le.mpr hf (cost_value (.inr i))

def main (m : ℕ) := m - 1 - 2 * Nat.clog 2 m

theorem arity (hm : 11 ≤ m) : m ≤ 2^((m-3)/2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : 13 ≤ m
    · have hh := ih (m-2) (by omega) (by omega)
      rw [show (m-3)/2 = (m-2-3)/2 + 1 by omega,pow_succ]
      omega
    rcases (show m = 11 ∨ m = 12 by omega) with rfl|rfl <;> decide

theorem main_bounds (hm : 11 ≤ m) :
    1 < (main m)^2 ∧ (main m)^2 < 2^(m-(main m+1)) ∧ main m+1+5 ≤ m := by
  have hu := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (arity hm)
  have hl : 2 < Nat.clog 2 m := by
    by_contra! hn
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hn
    omega
  unfold main
  refine ⟨?_,?_,by omega⟩
  · have he : 2 ≤ m - 1 - 2 * Nat.clog 2 m := by omega
    exact lt_of_lt_of_le (by decide : 1 < 2^2) (Nat.pow_le_pow_left he _)
  have he : m - 1 - 2 * Nat.clog 2 m < 2 ^ Nat.clog 2 m := by
    have := Nat.le_pow_clog (by decide : 1 < 2) m
    omega
  rw [show m-(m-1-2*Nat.clog 2 m+1) = Nat.clog 2 m * 2 by omega,pow_mul]
  exact Nat.pow_lt_pow_left he (by decide)

theorem singleton_packing (hm : 11 ≤ m) (f : BooleanFunction m) :
    ∃ U : Index (main m) → Pool m, Deck.Independent {f} U := by
  obtain ⟨hl,hc,hn⟩ := main_bounds hm
  exact packing _ (by simpa using hn) hl hc

open QGCT.LinearRank (Rank GateBound)

theorem singleton_penalty {p : Rank (BooleanFunction m)} {b : ℝ}
    (hm : 11 ≤ m) {f : BooleanFunction m} (hi : f ∉ inputs m)
    (g : GateBound p b) (hf : p.value (inputs m) = 0) :
    (((main m : ℝ)^2)-1) * (p.value {f} - b) ≤
      (poolCost (Set.univ : Pool m) : ℝ)*b - p.value Set.univ := by
  obtain ⟨hl,hc,hn⟩ := main_bounds hm
  have ho : Sparse.outputs {f} = 1 := by
    unfold Sparse.outputs
    have he : ({f} : Pool m) \ inputs m = {f} := by
      ext g
      simp
      rintro rfl
      exact hi
    rw [he,Set.ncard_singleton]
  simpa only [ho,Nat.cast_one,one_mul] using penalty {f} (by simpa using hn) hl hc g hf

end Pivot

end QGCT.Catalog
