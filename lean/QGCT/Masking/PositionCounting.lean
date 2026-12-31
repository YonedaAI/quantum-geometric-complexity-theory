module

public import QGCT.Masking.PositionCircuit
public import QGCT.Masking.PriceGap
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Large indistinguishable classes for fixed pools

One reference polynomial circuit has at least 2^(2^m) tables with
the very same joint translated samples on the prescribed pools.
Maximizing submodular price within that class produces a single
witness for all admissible price thresholds simultaneously.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Batch QGCT.Voting
open Cslib.Circuits.Boolean (interpretation)

namespace Positions

variable {n k m r : ℕ}

def budget (n : ℕ) := positionCost n n n

theorem budget_poly : PolynomiallyBounded budget := by
  unfold budget positionCost evalCost stepCost
  fun_prop

theorem positionCost_le_budget (hm : 0 < m) : positionCost k m r ≤ budget (Width k m r) := by
  have hk : k ≤ Width k m r := (Nat.le_mul_of_pos_right k hm).trans (by unfold Width; omega)
  have hm' : m ≤ Width k m r := by unfold Width; omega
  have hr : r ≤ Width k m r := by unfold Width; omega
  unfold budget positionCost evalCost stepCost
  gcongr

theorem many_matches (hm : 0 < m) (hr : m ≤ r) (F : Family (Width k m r))
    (hc : 2^(m+r) * ∑ D ∈ F, D.card^(k+1) < (2^r)^(k+1)) :
    ∃ g : BooleanFunction (Width k m r),
      complexity interpretation (single g) ≤ positionCost k m r ∧
      2^(2^m) ≤ {f | Matches F f g}.ncard := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero r := ⟨by omega⟩
  let _ : Fintype (WordField r) := Fintype.ofEquiv _ (encode (wordBasis r))
  obtain ⟨z,hz⟩ := exists_sparse_address (wordBasis r) hr F hc
  let A := address (wordBasis r) m z
  refine ⟨onGraph k A (fun _ => false),onGraph_cost _ _,?_⟩
  have he : (Set.range (onGraph k A)).ncard = 2^(2^m) := by
    rw [Set.ncard_range_of_injective (onGraph_injective A k)]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  rw [← he]
  apply Set.ncard_mono
  rintro _ ⟨f,rfl⟩
  exact hz.matches A f _

theorem max_price {F : Family n} {g : BooleanFunction n}
    (hc : 2^(2^m) ≤ {f | Matches F f g}.ncard) :
    ∃ f, Matches F f g ∧ ∀ s : ℕ, classExponent n s < 2^m → (s : ℝ) < maximumPrice {f} := by
  classical
  let S := {f | Matches F f g}
  obtain ⟨f,hf,hmax⟩ := Set.exists_max_image S (fun f => maximumPrice {f}) (Set.toFinite _)
    ⟨g,Matches.refl F g⟩
  refine ⟨f,hf,fun s hs => ?_⟩
  by_contra! hn
  let T := {u : BooleanFunction n | maximumPrice {u} ≤ (s : ℝ)}
  have hst : S ⊆ T := fun u hu => (hmax u hu).trans hn
  have ht : T.ncard ≤ 2^classExponent n s := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact class_card n s
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hs).not_ge
    (hc.trans ((Set.ncard_mono hst).trans ht))

theorem position_gap (hm : 0 < m) (hr : m ≤ r) (F : Family (Width k m r))
    (hc : 2^(m+r) * ∑ D ∈ F, D.card^(k+1) < (2^r)^(k+1)) :
    ∃ f g, Matches F f g ∧ complexity interpretation (single g) ≤ budget (Width k m r) ∧
      ∀ s : ℕ, classExponent (Width k m r) s < 2^m → (s : ℝ) < maximumPrice {f} := by
  obtain ⟨g,hg,hc⟩ := many_matches hm hr F hc
  obtain ⟨f,hf,hm'⟩ := max_price hc
  exact ⟨f,g,hf,hg.trans (positionCost_le_budget hm),hm'⟩

end Positions

end QGCT.Masking
