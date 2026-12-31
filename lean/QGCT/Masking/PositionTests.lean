module

public import QGCT.Masking.PositionResponse

/-!
# Restricted certificates versus target-dependent tests

A complete restricted test must force preservation of polynomial
complexity and hence satisfy the position lower bound. In the opposite
regime the same hard family has polynomial-length unrestricted tests
and no test at all supported on any prescribed pool, even if order and
sample length may depend on the target.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Filter

namespace Positions

variable {n s : ℕ} {F : Pools}

/-- This permits any order or list length at the chosen width. -/
def CompleteSize (F : Pools) : Prop :=
  ∀ f : Tables, ¬ PolynomiallyBounded (fun n => size (f n)) →
    ∀ d N : ℕ, ∃ n ≥ N, ∃ k m : ℕ, SupportedTest (F n) k m (f n) (Small (n^d))

def CompletePrice (F : Pools) : Prop :=
  ∀ f : Tables, ¬ PolynomiallyBounded (fun n => batchSize (f n)) →
    ∀ d N : ℕ, ∃ n ≥ N, ∃ k m : ℕ, SupportedTest (F n) k m (f n) (Cheap (n^d))

theorem CompleteSize.preserves (h : CompleteSize F) : PreservesSize F := by
  intro f g ha hg
  by_contra hf
  obtain ⟨d,hd⟩ := hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  obtain ⟨n,hn,k,m,ht⟩ := h f hf d N
  exact (ha n).no_supported_test (hN n hn) k m ht

theorem CompletePrice.preserves (h : CompletePrice F) : PreservesPrice F := by
  intro f g ha hg
  by_contra hf
  obtain ⟨d,hd⟩ := hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  obtain ⟨n,hn,k,m,ht⟩ := h f hf d N
  have hh : Cheap (n^d) (g n) := Nat.ceil_le.mp (hN n hn)
  exact (ha n).no_supported_test hh k m ht

theorem complete_scale (h : CompleteSize F ∨ CompletePrice F) : NecessaryScale F :=
  necessary_scale (h.imp CompleteSize.preserves CompletePrice.preserves)

theorem complete_exponential (h : CompleteSize F ∨ CompletePrice F) {A : ℕ}
    (ha : ∀ᶠ n in atTop, (F n).card ≤ 2^(A*n)) :
    ∃ C : ℕ, ∀ᶠ n in atTop, deficit (F n)^2 ≤ C * n * (Nat.log 2 n+1) :=
  exponential_family_bound (h.imp CompleteSize.preserves CompletePrice.preserves) ha

def TestGap (F : Family n) (f : BooleanFunction n) (s : ℕ) : Prop :=
  CircuitTest (n+2) (halfOrder n) s f ∧ BatchTest (n+2) (halfOrder n) s f ∧
    ∀ k m, ¬ SupportedTest F k m f (Small s) ∧ ¬ SupportedTest F k m f (Cheap s)

theorem test_gap_of_match {F : Family n} {f g : BooleanFunction n} (h : Matches F f g)
    (hg : size g ≤ s) (hp : (reconstruction n (n+2) s : ℝ) < maximumPrice {f}) :
    TestGap F f s := by
  have hs : reconstruction n (n+2) s < size f :=
    Nat.cast_lt (α := ℝ) |>.mp (hp.trans_le (maximum_complexity _))
  exact ⟨circuit_converse (by omega) (resolves _) hs,batch_converse (by omega) (resolves _) hp,
    h.no_supported_tests hg⟩

theorem finite_test_gap (F : Family n) (hs : budget n ≤ s)
    (hc : classExponent n (reconstruction n (n+2) s) < 2^hiddenWidth F) :
    ∃ f g, Matches F f g ∧ size g ≤ budget n ∧ TestGap F f s := by
  obtain ⟨f,g,ha,he,hp⟩ := family_gap F
  exact ⟨f,g,ha,he,test_gap_of_match ha (he.trans hs) (hp _ hc)⟩

theorem test_gap_of_growth (h : SmallPools F) :
    ∃ f g : Tables, (∀ n, Matches (F n) (f n) (g n)) ∧
      (∀ n, size (g n) ≤ budget n) ∧
      ∀ s : ℕ → ℕ, PolynomiallyBounded s → (∀ᶠ n in atTop, budget n ≤ s n) →
        ∀ᶠ n in atTop, TestGap (F n) (f n) (s n) := by
  obtain ⟨f,g,ha,he,hp⟩ := position_gap_of_growth h
  refine ⟨f,g,ha,he,fun s hs hb => ?_⟩
  have hr := hp _ (reconstruction_poly (B := fun n => n+2) hs (by fun_prop))
  filter_upwards [hr,hb] with n hn hbn
  exact test_gap_of_match (ha n) ((he n).trans hbn) hn.1

end Positions

end QGCT.Masking
