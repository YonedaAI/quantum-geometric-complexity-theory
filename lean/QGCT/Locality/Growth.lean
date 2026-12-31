module

public import QGCT.Locality.Lookup

/-!
# Counting every gate in the weighted masking family
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

open Filter

theorem mass_budget :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, (r+1)*budget n r ≤ (r+1)*(16*n) + 193*4^r := by
  filter_upwards [eventually_small,eventually_ge_atTop 1,
    Nat.eventually_mul_pow_le_pow 112 2 (show 1 < 2 by decide)] with r hs hr hp n
  have he : 28*(r+1)^2 ≤ 2^r := by
    have h : (r+1)^2 ≤ (2*r)^2 := Nat.pow_le_pow_left (by omega) _
    linarith
  have hx : 28*(r+1)^2 * 2^r ≤ 4^r := by
    rw [show (4:ℕ)^r = 2^r * 2^r by rw [← mul_pow]; rfl]
    exact Nat.mul_le_mul_right _ he
  have hh := combined hs r
  rw [show r+r+6=2*r+6 by omega,pow_add,pow_mul] at hh
  norm_num at hh
  unfold budget setup
  linarith only [hx,hh]

variable {I : Type*} [Fintype I]

theorem four (n r : ℕ) (hb : (r+1)*budget n r ≤ (r+1)*(16*n) + 193*4^r)
    (p : Model n I) (J : Finset I)
    (hr : ∀ i ∈ J, (p.row i).points.card ≤ 4^r)
    {S : Pool n} (hs : inputs n ⊆ S) (f : BooleanFunction n) :
    ((r:ℝ)+1) * p.total J S f ≤ ((r:ℝ)+1)*(46*n) + 555*4^r := by
  have he : r+1 ≤ 4^r :=
    (Nat.lt_two_pow_self (n := r)).trans_le (Nat.pow_le_pow_left (by decide) _)
  have hh := mul_le_mul_of_nonneg_left (mask_bound p J r hr hs f)
    (by positivity : (0:ℝ) ≤ r+1)
  have hx : ((r:ℝ)+1)*budget n r ≤ (r+1:ℝ)*(16*n) + 193*4^r := by exact_mod_cast hb
  have hu : (r:ℝ)+1 ≤ 4^r := by exact_mod_cast he
  linarith only [hh,hx,hu,show 0 ≤ ((r:ℝ)+1)*n by positivity,show 0 ≤ (4:ℝ)^r by positivity]

theorem height {k : ℕ} (hk : 0 < k) :
    let r := Nat.log 4 k+1
    k ≤ 4^r ∧ 4^r ≤ 4*k ∧ Nat.log 2 k+1 ≤ 2*(r+1) := by
  dsimp only
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 4) k
  refine ⟨hh.le,?_,?_⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hk.ne')
  have hx : k < 2^(2*(Nat.log 4 k+1)) := by rw [pow_mul]; exact hh
  have hu := Nat.log_lt_of_lt_pow hk.ne' hx
  omega

end QGCT.Locality
