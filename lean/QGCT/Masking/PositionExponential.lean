module

public import QGCT.Masking.PositionTradeoff

/-!
# Sharp position scale for an exponentially large family

With 2^O(n) pools, the condition h² = O(n log n) implies the order
condition automatically. In the upper bound the reconstruction
margin parameter can be set to n+2 throughout.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter

namespace Positions

variable {h : ℕ → ℕ}

def Exponential (h : ℕ → ℕ) (P : Pools) : Prop :=
  (∃ A : ℕ, ∀ᶠ n in atTop, (P n).card ≤ 2^(A*n)) ∧
    ∀ᶠ n in atTop, ∀ U ∈ P n, U.card ≤ 2^(n-h n)

def Fits (h : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ n in atTop, h n ^ 2 ≤ C * n * (Nat.log 2 n+1)

theorem digits_growth (C : ℕ) : ∀ᶠ n in atTop, C * digits n ≤ n := by
  filter_upwards [power_domination (2*C),eventually_ge_atTop 2] with n hn h2
  have hh : 2^digits n ≤ n^2 := by
    rw [digits,pow_succ]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega : n ≠ 0))).trans
      (by nlinarith)
  apply (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp
  rw [Nat.mul_comm,pow_mul]
  rw [pow_mul] at hn
  exact (Nat.pow_le_pow_left hh _).trans hn.le

theorem inflated_fits (hh : Fits h) : ∀ᶠ n in atTop, h n + 2*digits n ≤ n := by
  obtain ⟨C,hc⟩ := hh
  filter_upwards [hc,digits_growth (2*C+8),eventually_ge_atTop 1] with n hn hd h1
  have hp := inflated_deficit h1 (le_refl n) hn
  have he := Nat.mul_le_mul_right n hd
  nlinarith

theorem required_zero_iff (h : ℕ → ℕ) : Required (fun _ => 0) h ↔ Fits h := by
  simp only [Required,Nat.zero_add]
  refine ⟨And.right,fun hh => ⟨?_,hh⟩⟩
  refine ⟨0,?_⟩
  filter_upwards [inflated_fits hh] with n hn
  have hl : n < 2^(n-h n) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (show digits n ≤ n-h n by omega))
  simp [Nat.div_eq_of_lt (show n < 2^(n-h n)+1 by omega)]

theorem exponential_iff (h : ℕ → ℕ) :
    (∃ P : Pools, Exponential h P ∧ (PreservesSize P ∨ PreservesPrice P)) ↔ Fits h := by
  rw [← required_zero_iff,← preservation_iff]
  simp only [Exponential,Within,Nat.zero_add]

theorem exponential_majority_iff (h : ℕ → ℕ) :
    (∃ P : Pools, Exponential h P ∧ ∀ᶠ n in atTop, Reconstructs (n+2) (P n)) ↔ Fits h := by
  constructor
  · rintro ⟨P,hw,hr⟩
    have hp : Reconstructible P := ⟨fun n => n+2,by fun_prop,hr⟩
    exact (exponential_iff _).mp ⟨P,hw,Or.inl hp.preserves.1⟩
  intro hh
  have hw := inflated_fits hh
  obtain ⟨C,hc⟩ := hh
  have he : ∀ᶠ n in atTop, ∃ F : Family n, F.card ≤ 2^((4*C+21)*n) ∧
      (∀ U ∈ F, U.card ≤ 2^(n-h n)) ∧ Reconstructs (n+2) F := by
    filter_upwards [hw,hc,eventually_ge_atTop 2] with n hn hp h2
    have h1 : 0 < n := by omega
    obtain ⟨F,hf,hF,hr⟩ := normalized_menu h1 (le_refl n) hn (le_refl (n+2))
      (inflated_deficit h1 (le_refl n) hp)
    rw [show 2*(2*C+8)+5 = 4*C+21 by ring] at hf
    exact ⟨F,hf,fun U hu => (hF U hu).trans (absorb_overhead h2 hn),hr⟩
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
