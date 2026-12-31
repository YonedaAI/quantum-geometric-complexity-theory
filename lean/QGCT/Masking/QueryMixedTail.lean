module

public import QGCT.Masking.QueryMixedGrowth

/-!
# Why arbitrarily many low-precision powers cannot repair missing orders

At each width and order there may be any set of available cycle
counts. Only the orders in the noisy tail need a polynomial upper
bound. Even giving the accurate part exactly does not change the
necessity of a sufficiently high accurate even order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter
open scoped Classical

namespace Coherent.Mixed

abbrev Schedule := ℕ → ℕ → Set ℕ

def Uses (U : Schedule) (j n : ℕ) := {d | ∃ c ∈ U n d, 0 < c ∧ c ≤ j}

def Capped (U : Schedule) (j : ℕ) :=
  ∃ D, PolynomiallyBounded D ∧ ∀ᶠ n in atTop, ∀ d, ∀ c ∈ U n d, j < c → d ≤ D n

def Reads (U : Schedule) (b : ℝ) : Magnitude.Tests := fun n f g =>
  ∀ d, ∀ c ∈ U n d, ∀ xs : Fin d → BitString n,
    |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤ 1/b^n

variable {U : Schedule} {j : ℕ} {b : ℝ}

theorem required_of {T : Magnitude.Tests} (hc : Capped U j) (hb : 0 < b) (he : b^2 < 2^(j+2))
    (ht : ∀ᶠ n in atTop, ∀ f g, Magnitude.Signed (Uses U j n) f g → Reads U b n f g → T n f g)
    (hp : Magnitude.Preserves T size ∨ Magnitude.Preserves T batchSize) :
    Magnitude.Enough (Uses U j) := by
  obtain ⟨D,hd,hD⟩ := hc
  obtain ⟨P,hP,hb'⟩ := tail_bound hd hb he
  let t := Magnitude.depth (Uses U j)
  let m := fun n => hidden n (t n) P
  choose f g hs ha hg hf using fun n => width hP n (D n) (Uses U j n)
  have hh : ∀ᶠ n in atTop, T n (f n) (g n) := by
    filter_upwards [hD,hb',ht] with n hn hl ht'
    apply ht' _ _ (hs n)
    intro d c hu xs
    rcases Nat.eq_zero_or_pos c with rfl|hc
    · rw [pow_zero,pow_zero,sub_self,abs_zero,zero_div]
      positivity
    rcases le_or_gt c j with hj|hj
    · rw [hs n d ⟨c,hu,hc,hj⟩ xs,sub_self,abs_zero,zero_div]
      positivity
    exact hl _ (fits n (t n) P) _ _ (ha n) d (hn d c hu hj) c hj xs
  have hG : PolynomiallyBounded (fun n => size (g n)) := (budget_poly hd).1.mono_of_le hg
  have hF : PolynomiallyBounded (fun n => batchSize (f n)) := by
    rcases hp with h|h
    · exact batch_poly_of_size ((h f g hh).mpr hG)
    exact (h f g hh).mpr (batch_poly_of_size hG)
  have hM : PolynomiallyBounded (fun n => 2^m n) := (classExponent_poly hF).mono_of_le hf
  apply (scale_iff_bigO t).mp
  exact (show PolynomiallyBounded (fun n => ((2^m n)^P * 2^P)^2 * 4)
    by fun_prop).mono_of_le fun n => hidden_le hP n (t n)

theorem required (hc : Capped U j) (hb : 0 < b) (he : b^2 < 2^(j+2))
    (hp : Magnitude.Preserves (Reads U b) size ∨ Magnitude.Preserves (Reads U b) batchSize) :
    Magnitude.Enough (Uses U j) :=
  required_of hc hb he (Eventually.of_forall fun _ _ _ _ h => h) hp

end Coherent.Mixed

end QGCT.Masking
