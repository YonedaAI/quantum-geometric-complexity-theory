module

public import QGCT.Masking.TensorTradeoff

/-!
# The unrestricted margin and tensor order on exponentially many pools

At every admissible position deficit, a universal family suffices with
the very same margin n+2 and half-order as the unrestricted theorem.
Consequently no increase in the number of majority voters is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Positions

variable {h : ℕ → ℕ}

theorem Fits.inflate (hh : Fits h) : Fits (fun n => h n + 2*digits n) := by
  obtain ⟨C,hc⟩ := hh
  refine ⟨2*C+8,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with n hn h1
  exact inflated_deficit h1 (le_refl n) hn

theorem half_order_split {w n : ℕ} (hw : w+2*digits n+2 ≤ n) :
    2 ≤ halfOrder n ∧ 2^w ≤ (n+2)^(2*(halfOrder n-1)) ∧
      2^n ≤ (n+2)^(2*halfOrder n) := by
  have hr : 2^(n+1) ≤ (n+2)^(2*halfOrder n) := resolves n
  have hp : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh : n+2 ≤ 2^(digits n+1) := by
    have hu : n < 2^(digits n) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ]
    omega
  have he : 2^w * (n+2)^2 ≤ 2^n := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : 2 ≤ halfOrder n := by
    by_contra! hx
    have hh' : (n+2)^(2*halfOrder n) ≤ (n+2)^2 := Nat.pow_le_pow_right (by omega) (by omega)
    have hm := Nat.le_mul_of_pos_left ((n+2)^2) (by positivity : 0 < 2^w)
    omega
  refine ⟨ht,?_,hp.le.trans hr⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (n+2)^2)
  rw [← pow_add,show 2*(halfOrder n-1)+2 = 2*halfOrder n by omega]
  exact he.trans (hp.le.trans hr)

theorem half_order_family {n h C : ℕ} (hn : 2 ≤ n) (hw : h+4*digits n+2 ≤ n)
    (hc : h^2 ≤ C*n*digits n) :
    ∃ F : Family n, F.card ≤ 2^((4*C+21)*n) ∧
      (∀ U ∈ F, U.card ≤ 2^(n-h)) ∧ TensorReconstructs (n+2) (halfOrder n) F := by
  have hp : 0 < n := by omega
  have ht : h+2*digits n ≤ n := by omega
  obtain ⟨hk,hs,hr⟩ := half_order_split (show (h+2*digits n)+2*digits n+2 ≤ n by omega)
  obtain ⟨F,hf,hF,hu⟩ := tensor_menu_split hp (le_refl n) ht (le_refl (n+2))
    (inflated_deficit hp (le_refl n) hc) hk hs hr
  rw [show 2*(2*C+8)+5 = 4*C+21 by ring] at hf
  exact ⟨F,hf,fun U hv => (hF U hv).trans (absorb_overhead hn ht),hu⟩

theorem half_order_iff (h : ℕ → ℕ) :
    (∃ P : Pools, Exponential h P ∧
      ∀ᶠ n in atTop, TensorReconstructs (n+2) (halfOrder n) (P n)) ↔ Fits h := by
  constructor
  · rintro ⟨P,hw,hr⟩
    exact (exponential_majority_iff _).mp
      ⟨P,hw,hr.mono (fun _ hn => hn.profiles)⟩
  intro hh
  have hw := inflated_fits hh.inflate.inflate
  obtain ⟨C,hc⟩ := hh
  have he : ∀ᶠ n in atTop, ∃ F : Family n, F.card ≤ 2^((4*C+21)*n) ∧
      (∀ U ∈ F, U.card ≤ 2^(n-h n)) ∧ TensorReconstructs (n+2) (halfOrder n) F := by
    filter_upwards [hw,hc,eventually_ge_atTop 2] with n hn hp h2
    have := digits_pos n
    exact half_order_family h2 (by omega) hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  choose Q hq using hN
  let P : Pools := fun n => if hv : N ≤ n then Q n hv else ∅
  refine ⟨P,⟨⟨4*C+21,?_⟩,?_⟩,?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa [P,hn] using (hq n hn).1
  · filter_upwards [eventually_ge_atTop N] with n hn
    simpa [P,hn] using (hq n hn).2.1
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa [P,hn] using (hq n hn).2.2

end Positions

end QGCT.Masking
