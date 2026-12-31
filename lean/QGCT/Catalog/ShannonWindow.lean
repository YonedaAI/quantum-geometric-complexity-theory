module

public import QGCT.Catalog.Requests
public import Cslib.Computability.Circuit.Boolean.Lupanov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An integral scale for the largest singleton circuit cost

Use CSLib's formal Lupanov bound uniformly over all Boolean functions.
The estimates below keep the cost and every counting exponent integral.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

/-- An allowance for every individual function and for the input count. -/
def budget (m : ℕ) := max m (Finset.univ.sup (fun f : BooleanFunction m =>
    complexity interpretation (single f)))

theorem arity (m : ℕ) : m ≤ budget m := le_max_left _ _

theorem charge (f : BooleanFunction m) :
    complexity interpretation (single f) ≤ budget m :=
  (Finset.le_sup (f := fun g => complexity interpretation (single g))
    (Finset.mem_univ f)).trans (le_max_right _ _)

theorem square (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.pow_succ]
    nlinarith

theorem sharp_budget (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∀ m ≥ M, k*m*budget m ≤ (k+1)*2^m := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨u,hu⟩ := Lupanov.complexity_le (1 / k) (by positivity)
  refine ⟨max 4 u,fun m hm => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have he (f : BooleanFunction m) :
      k*m*complexity interpretation (single f) ≤ (k+1)*2^m := by
    have h := (le_div_iff₀ hm').mp (hu m (by omega) f)
    have t := mul_le_mul_of_nonneg_left h hk'.le
    rw [← mul_assoc (k : ℝ) (1 + _),mul_add,mul_one,mul_one_div_cancel (ne_of_gt hk')] at t
    have hf : (k : ℝ)*m*complexity interpretation (single f) ≤ (k+1)*2^m := by
      nlinarith only [t]
    exact_mod_cast hf
  unfold budget
  rcases le_total (Finset.univ.sup (fun f : BooleanFunction m =>
    complexity interpretation (single f))) m with h|h
  · rw [max_eq_left h,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_succ _) (square (by omega))
  rw [max_eq_right h]
  obtain ⟨f,_,hf⟩ := Finset.exists_max_image
    (Finset.univ : Finset (BooleanFunction m))
    (fun g => complexity interpretation (single g)) Finset.univ_nonempty
  exact (Nat.mul_le_mul_left _ (Finset.sup_le hf)).trans (he f)

/-- Any fixed additive change to the arity factor is absorbed by an
arbitrarily small rational slack on the number of rows. -/
theorem shifted_budget (k a : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∀ m ≥ M, k*(m+a)*budget m ≤ (k+1)*2^m := by
  obtain ⟨M,hM⟩ := sharp_budget (2*k) (by omega)
  refine ⟨max M (4*k*a),fun m hm => ?_⟩
  have he := hM m (by omega)
  have hu : m*budget m ≤ 2*2^m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by omega)
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact he.trans (Nat.mul_le_mul_right _ (by omega))
  have hv : 4*k*a*budget m ≤ m*budget m := Nat.mul_le_mul_right _ (by omega)
  nlinarith only [hu,hv,he]

theorem eventual_window :
    ∃ M : ℕ, ∀ m ≥ M, 2*budget m ≤ 2^m := by
  obtain ⟨M,hM⟩ := sharp_budget 1 (by decide)
  refine ⟨max M 4,fun m hm => ?_⟩
  have h := hM m (by omega)
  rw [Nat.one_mul] at h
  have hv := Nat.mul_le_mul_right (budget m) (show 4 ≤ m by omega)
  omega

/-- Raising the number of small requests to t gives at most the
(2t+1)-st power of the number of Boolean functions. -/
theorem eventual_count (t : ℕ) (ht : 0 < t) :
    ∃ M : ℕ, ∀ m ≥ M,
      Fintype.card (requests m (2*budget m)) ^ t ≤ (2^(2^m)) ^ (2*t+1) := by
  obtain ⟨U,hU⟩ := eventual_window
  obtain ⟨V,hV⟩ := shifted_budget (2*t) 8 (by omega)
  refine ⟨max U V,fun m hm => ?_⟩
  have ha := arity m
  apply (Nat.pow_le_pow_left (small_requests (by omega : m ≤ 2*budget m)
    (hU m (by omega))) _).trans
  rw [← Nat.pow_mul,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm _ t,Nat.mul_comm _ (2*t+1)]
  refine (Nat.mul_le_mul_left t (show allowance m (2*budget m) ≤ (m+8)*(2*budget m) by
    rw [allowance,Nat.add_mul,Nat.add_mul]
    omega)).trans ?_
  nlinarith only [hV m (by omega)]

end Sparse

end QGCT.Catalog
