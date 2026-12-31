module

public import QGCT.Masking.QueryLeadingProfile

/-!
# The whole two-site price curve

Relative to the price at full feature rank the curve is clipped
at a budget of s floor(log₂ s) bits. The estimate is uniform in
the query order, the metric space and the locations of the sites.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.TensorPricing Filter
open scoped Classical

namespace Coherent.Leading

open Witness

variable {K P n p r s q t d m : ℕ} {X : Type*} [PseudoMetricSpace X]

def PriceCurve (a b : X) (P n s q : ℕ) : Prop :=
  Relative P (sInf (networkPrices a b (matrix (Table.circuits n s) q)))
    (dist a b * min (bits #(masks n q)) (Nat.log 2 s*s:ℕ)) ∧
  Relative P (sInf (binaryNetworkPrices a b (matrix (Table.circuits n s) q)))
    (dist a b * min (Nat.clog 2 #(masks n q):ℝ) (Nat.log 2 s*s:ℕ))

theorem RankBounds.prices
    (h : RankBounds P (Nat.log 2 s*s) #(masks n q) (matrix (Table.circuits n s) q).rank)
    (a b : X) : PriceCurve a b P n s q := by
  have hl := h.logs bits bits_mono (by simp)
  have hh := h.logs (fun j => Nat.clog 2 j) (fun _ he => Nat.cast_le.mpr (Nat.clog_mono_right 2 he))
    (fun j => by rw [Nat.clog_pow _ _ (by decide)])
  unfold PriceCurve
  rw [(optimal_networkPrice ..).csInf_eq,(optimal_binaryNetworkPrice ..).csInf_eq,twoSitePrice]
  exact ⟨hl.scale dist_nonneg,hh.scale dist_nonneg⟩

theorem profile (hP : 0 < P) :
    ∃ j : ℕ, 0 < j ∧ ∀ n, 32 ≤ n → ∀ s, n^j ≤ s → s*n^j ≤ 2^n →
      ∀ q, RankBounds P (Nat.log 2 s*s) #(masks n q) (matrix (Table.circuits n s) q).rank := by
  obtain ⟨K,hK,hl⟩ := ((eventually_ge_atTop (14*(P+1))).and
    (Interior.lower_cutoffs (by omega : 0 < 2*P+1))).exists
  refine ⟨2*K,by omega,?_⟩
  intro n hn s hs hu q
  obtain ⟨p,r,rfl,hp,_,hi⟩ := interior_of_power hn (by omega) hs hu
  rw [hp]
  exact hi.profile hK (hl _ _ _ hi).2 q

theorem prices (hP : 0 < P) :
    ∃ j : ℕ, 0 < j ∧ ∀ n, 32 ≤ n → ∀ s, n^j ≤ s → s*n^j ≤ 2^n →
      ∀ q, ∀ a b : X, PriceCurve a b P n s q := by
  obtain ⟨j,hj,hh⟩ := profile hP
  exact ⟨j,hj,fun n hn s hs hu q => (hh n hn s hs hu q).prices⟩

end Coherent.Leading

end QGCT.Masking
