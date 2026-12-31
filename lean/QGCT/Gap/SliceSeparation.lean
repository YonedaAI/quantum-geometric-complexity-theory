module

public import QGCT.Gap.Tagged
public import QGCT.Submodular.Scale

/-!
# An exponential singleton separation for slice-invariant prices

One unrestricted submodular price is high on almost every member of
both tagged families. Every invariant price gives score zero on the
selected projections and at most two on the triple disjunctions.
The exceptional count is inherited from the unrestricted abundance
bound by one fixed input substitution.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open QGCT.Balance (width budget)

variable {r b δ : ℕ}

theorem tagged_abundance (hr : 10 ≤ r) :
    ∃ p : SubmodPrice (r+4) (budget r),
      (univ.filter fun g : BooleanFunction r =>
        4 * (p.value {selected g} + 2 * budget r) < width r * budget r ∨
        4 * (p.value {tagged g} + 2 * budget r) < width r * budget r).card ≤
          r + 2^(2^r/2) := by
  obtain ⟨q,hq⟩ := Balance.near_sqrt hr
  refine ⟨Voting.pullback q (recover r),(card_le_card ?_).trans hq⟩
  intro g hg
  have hs := recover_bound q (selected g)
  have ht := recover_bound q (tagged g)
  rw [recover_selected] at hs
  rw [recover_tagged] at ht
  obtain ⟨hu,h⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hu,by omega⟩

theorem width_exp (hr : 39 ≤ r) : 8 * 2^(r/3) ≤ width r := by
  have hh (k : ℕ) (hk : 13 ≤ k) : 128*(3*k+12) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  let k := r/3
  have hh' : 128*(r+10) ≤ 2^k :=
    le_trans (Nat.mul_le_mul_left _ (by unfold k; omega)) (hh k (by unfold k; omega))
  apply Balance.width_iff.mpr
  calc
    _ = 2^k * 2^k * (128*(r+10)) := by unfold k; ring
    _ ≤ 2^k * 2^k * 2^k := Nat.mul_le_mul_left _ hh'
    _ ≤ 2^r := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)

theorem large_pair (hr : 39 ≤ r) :
    ∃ (p : SubmodPrice (r+4) (budget r)) (g : BooleanFunction r),
      2^(r/3) * budget r ≤ p.value {selected g} ∧
      2^(r/3) * budget r ≤ p.value {tagged g} := by
  obtain ⟨p,hp⟩ := tagged_abundance (show 10 ≤ r by omega)
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card
    (hp.trans_lt (Balance.exceptional_lt (by omega)))
  simp only [mem_filter,mem_univ,true_and,not_or,not_lt] at hg
  have hw := Nat.mul_le_mul_right (budget r) (width_exp hr)
  rw [Nat.mul_assoc] at hw
  have hl := Nat.mul_le_mul_right (budget r) (show 2 ≤ 2^(r/3) from
    (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨p,g,by omega,by omega⟩

theorem maximum_of_units (p : SubmodPrice (r+4) b) (hb : 0 < b)
    (f : BooleanFunction (r+4)) (h : 2^(r/3)*b ≤ p.value {f}) :
    (2 : ℝ)^(r/3) ≤ maximumPrice {f} := by
  apply le_trans _ (price_le_maximum p hb {f})
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast h

theorem singleton_separation (hr : 39 ≤ r) :
    ∃ g : BooleanFunction r,
      (2 : ℝ)^(r/3) ≤ maximumPrice {selected g} ∧
      (2 : ℝ)^(r/3) ≤ maximumPrice {tagged g} ∧
      (∀ s : BitString r, tagged g ∘ tags r 4 s =
        Cover.target (if g s then leftTriple else rightTriple)) ∧
      ∀ (p : Pool (r+4) → ℕ) (b : ℕ), GateBudget p b →
        Invariant (tags r 4) p → p {selected g} = 0 ∧ p {tagged g} ≤ 2*b := by
  obtain ⟨p,g,hs,ht⟩ := large_pair hr
  refine ⟨g,maximum_of_units p (Balance.budget_pos _) _ hs,
    maximum_of_units p (Balance.budget_pos _) _ ht,tagged_slice g,?_⟩
  intro q b hq h
  exact ⟨Nat.eq_zero_of_le_zero (h.local_zero.selected hq g),by simpa using h.local_zero.tagged hq g⟩

theorem local_increment (hr : 39 ≤ r) :
    ∃ (p : SubmodPrice (r+4) (budget r)) (f : BooleanFunction (r+4)),
      Seen (tags r 4) (inputs (r+4)) f ∧
      (∀ s, slice (tags r 4) s (insert f (inputs (r+4))) =
        slice (tags r 4) s (inputs (r+4))) ∧
      p.value (inputs (r+4)) + 2^(r/3) * budget r ≤ p.value (insert f (inputs (r+4))) := by
  obtain ⟨p,g,hs,_⟩ := large_pair hr
  refine ⟨p,selected g,selected_seen g,fun s => ?_,?_⟩
  · rw [slice,Set.image_insert_eq]
    exact Set.insert_eq_of_mem (selected_seen g s)
  rw [p.free,zero_add]
  exact hs.trans (p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

end QGCT.Gap.Slices
