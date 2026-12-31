module

public import QGCT.Masking.QueryProfileLaw

/-!
# An elementary product criterion in bits

For a budget A, preservation is equivalent to n = O((t+1) log₂ A),
with 2t the largest usable even order capped at 2n. Constant factors
in t or in the bit length of the budget do not change the criterion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

def Coverage (A D : ℕ → ℕ) :=
  ∃ c : ℕ, ∀ᶠ n in atTop, n ≤ c * Nat.log 2 (A n) * (D n + 1)

def BelowFull (A : ℕ → ℕ) := ¬ Fits A (fun n => 2^n)

theorem fits_bits (ha : Base A) :
    Fits A (fun n => 2^(n/(D n+1))) ↔ Coverage A D := by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨2*d+1,?_⟩
    filter_upwards [hd,ha,eventually_ge_atTop 2] with n hn hh ht
    let z := Nat.log 2 (A n)
    have hz : 0 < z := Nat.log_pos (by decide) (ht.trans hh)
    have hu : A n ≤ 2^(z+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
    have hv := hn.trans (Nat.pow_le_pow_left hu d)
    rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2)] at hv
    have hw : n/(D n+1) + 1 ≤ (2*d+1)*z := by
      nlinarith only [hv,hz,Nat.mul_le_mul_left d (show 1≤z from hz)]
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le.trans (Nat.mul_le_mul_left _ hw)
  rintro ⟨d,hd⟩
  refine ⟨d,?_⟩
  filter_upwards [hd,ha,eventually_ge_atTop 1] with n hn hh ht
  apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : A n ≠ 0)) d)
  rw [← pow_mul,mul_comm (Nat.log ..)]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_of_le_mul (by rwa [mul_comm]))

theorem load_iff (ha : Base A) : Fits A (load U) ↔ Coverage A (Magnitude.depth U) :=
  fits_bits ha

theorem Coverage.mono (h : Coverage A D) (hc : ∀ᶠ n in atTop, D n+1 ≤ c*(F n+1)) :
    Coverage A F := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d*c,?_⟩
  filter_upwards [hc,hd] with n hn hh
  exact hh.trans ((Nat.mul_le_mul_left _ hn).trans_eq (by ring))

theorem Coverage.double : Coverage A (fun n => 2*D n) ↔ Coverage A D :=
  ⟨fun h => h.mono (c := 2) (Eventually.of_forall fun n => by omega),
   fun h => h.mono (c := 1) (Eventually.of_forall fun n => by omega)⟩

theorem interval_coverage (ha : Base A) :
    Fits A (load (Magnitude.interval D (fun _ => True))) ↔ Coverage A D := by
  rw [load_iff ha]
  let E := Magnitude.depth (Magnitude.interval D (fun _ => True))
  constructor
  · intro h
    apply h.mono (c := 1)
    filter_upwards with n
    rcases Nat.eq_zero_or_pos (E n) with hn|hn
    · change E n+1 ≤ _
      omega
    obtain ⟨t,ht,hu⟩ := Magnitude.attained hn
    have hp : 2*t ≤ D n := hu.1
    change E n ≤ t at ht
    change E n+1 ≤ _
    omega
  rintro ⟨d,hd⟩
  refine ⟨2*d+1,?_⟩
  filter_upwards [hd,ha,eventually_ge_atTop 2] with n hn hh ht
  have hz : 0 < Nat.log 2 (A n) := Nat.log_pos (by decide) (ht.trans hh)
  have hu : min n (D n/2) ≤ E n := Magnitude.le_extent ⟨Nat.mul_div_le ..,trivial⟩
  change n ≤ (2*d+1)*Nat.log 2 (A n)*(E n+1)
  by_cases hv : n ≤ E n
  · exact (hv.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hw : D n + 1 ≤ 2*(E n+1) := by omega
  apply hn.trans
  apply (Nat.mul_le_mul_left _ hw).trans
  rw [← mul_assoc,mul_right_comm d,mul_comm d]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end Coherent.Quotients.Fusion

end QGCT.Masking
