module

public import QGCT.Gap.GatherSaving

/-!
# Sharp total savings at each finite batch size

One singleton with at most 128B+4 inputs attains the universal
bound simultaneously for all positive N at most B. For self-dual
outputs a signed parity gives the smaller extremum N−1.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {B N n : ℕ}

theorem near_power (hb : 0 < B) :
    B ≤ 2*2^Nat.clog 2 ((B+1)/2) ∧ 2^Nat.clog 2 ((B+1)/2) ≤ B := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) ((B+1)/2)
  refine ⟨by omega,?_⟩
  by_cases hi : 1 < (B+1)/2
  · have hh := Nat.pow_pred_clog_lt_self 2 hi
    cases he : Nat.clog 2 ((B+1)/2) with
    | zero => simpa
    | succ e => rw [he,Nat.pred_succ] at hh; rw [pow_succ]; omega
  have hx : (B+1)/2 = 1 := by omega
  simpa [hx]

theorem sharp_interval (hb : 0 < B) :
    ∃ n ≤ 128*B+4, ∃ f : BooleanFunction n, ∀ N, 0 < N → N ≤ B →
      N * profileCost 2 {f} + 1 = invariantCost 2 {f} N + 3*N/2 := by
  let r := Nat.clog 2 ((B+1)/2)
  obtain ⟨h₁,h₂⟩ := near_power hb
  refine ⟨4+128*2^r,by unfold r; omega,ManyCopies.target (2^r),?_⟩
  have hk : 32*2^r = 2^(r+5) := by rw [pow_add,mul_comm]; rfl
  intro N hn ht
  exact ManyCopies.exact_batch (by positivity) hk hn (by unfold r; omega)

def totalSaving (S : Pool n) (N : ℕ) := N * profileCost 2 S - invariantCost 2 S N

theorem totalSaving_le (S : Pool n) (hn : 0 < N) :
    totalSaving S N ≤ 3*N/2-1 := by
  have := two_row_integral S hn
  unfold totalSaving
  omega

theorem totalSaving_sharp (hn : 0 < N) :
    IsGreatest {z : ℕ | ∃ n ≤ 128*N+4, ∃ f : BooleanFunction n, totalSaving {f} N = z}
      (3*N/2-1) := by
  constructor
  · obtain ⟨n,h,f,hf⟩ := sharp_interval hn
    exact ⟨n,h,f,by have := hf N hn le_rfl; unfold totalSaving; omega⟩
  rintro _ ⟨_,_,f,rfl⟩
  exact totalSaving_le {f} hn

theorem selfdual_saving_le {S : Pool n} (hs : DualPool S) (hn : 0 < N) :
    totalSaving S N ≤ N-1 := by
  have := selfdual_finite hn hs ((cost_spec (profile_access n 2 1 0) S N).left 0)
  unfold totalSaving invariantCost invariantRules
  omega

theorem selfdual_sharp_interval (hb : 0 < B) :
    ∃ n ≤ 8*B+2, ∃ f : BooleanFunction n, DualPool {f} ∧
      ∀ N, 0 < N → N ≤ B → totalSaving {f} N = N-1 := by
  let r := Nat.clog 2 ((2*B+1)/2)
  obtain ⟨h₁,h₂⟩ := near_power (by omega : 0 < 2*B)
  refine ⟨2^(r+2)+2,by rw [pow_add]; unfold r; omega,signedWire (powerParity r),?_,?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact signed_dual _
  intro N hn ht
  obtain ⟨hx,hy,_⟩ := signed_power_gap r N
  have hc : N ⌈/⌉ 2^r = 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div,Nat.div_eq_of_lt_le (k := 1)]
    all_goals unfold r; omega
  rw [totalSaving,hx,hy,hc,Nat.mul_succ N (r+1)]
  omega

theorem selfdual_saving_sharp (hn : 0 < N) :
    IsGreatest {z : ℕ | ∃ n ≤ 8*N+2, ∃ f : BooleanFunction n, DualPool {f} ∧
      totalSaving {f} N = z} (N-1) := by
  constructor
  · obtain ⟨n,h,f,hs,hf⟩ := selfdual_sharp_interval hn
    exact ⟨n,h,f,hs,hf N hn le_rfl⟩
  rintro _ ⟨_,_,f,hs,rfl⟩
  exact selfdual_saving_le hs hn

end QGCT.Gap.Slices
