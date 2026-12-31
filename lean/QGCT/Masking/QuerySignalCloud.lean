module

public import QGCT.Masking.QuerySignalModulus

/-!
# Arbitrary powers at short and long orders on a common cloud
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

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

theorem normalized_abs (f : BooleanFunction n) (xs : Fin d → BitString n) :
    |normalized f xs| ≤ 1 := by
  rw [normalized,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),div_le_iff₀ (by positivity),one_mul]
  exact absolute_moment ..

theorem permitted_near (h : Permitted W E₀ r n q) (hq : q ≤ 2^n)
    (ht : 2^r ≤ t) (hc : c+1 ∈ W n (2*t)) (he : 2*(2*t)*Noise.edits f g ≤ q) :
    Near f g (c+1) (2*t) (E₀ n (2*t) (c+1)) := by
  intro xs
  have hu : |normalized f xs - normalized g xs| ≤ (q:ℝ)/2^n := by
    rw [normalized,normalized,← sub_div,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Mixed.raw_edits f g xs).trans (by exact_mod_cast he)
  have hx : (q:ℝ)/2^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hq
  exact (power_modulus (normalized_abs ..) (normalized_abs ..) hu hx _).trans
    (by linarith only [h t ht c hc])

theorem Truncated.near (h : Truncated r f g)
    (hd : ∀ t ≥ 1, ∀ c, c+1 ∈ W n (2*t) → 2*t ≤ s)
    (he : ∀ d, ∀ c ∈ W n d, 0 ≤ E₀ n d c)
    (hq : 2*s*Noise.edits f g ≤ allowance W E₀ r n) :
    ReadsAt W E₀ n f g := by
  intro d c hc
  have hh := he _ _ hc
  cases c with
  | zero => intro xs; simpa only [pow_zero,sub_self,abs_zero] using hh
  | succ c =>
    by_cases hv : d < 2^(r+1) ∨ Odd d
    · intro xs
      rw [normalized,normalized,h d hv,sub_self,abs_zero]
      exact hh
    push Not at hv
    obtain ⟨t,ht⟩ := hv.2
    rw [← two_mul] at ht
    subst d
    have ht : 2^r ≤ t := by rw [pow_succ] at hv; omega
    have ht' : 1 ≤ t := (show 0<2^r by positivity).trans_le ht
    exact permitted_near (permitted_allowance he) allowance_le ht hc
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hd t ht' c hc))).trans hq)

def CloudAt (α : ℝ) (r : ℕ) := ∃ c l : ℕ, 0 < c ∧ ∀ᶠ n in atTop,
  ∀ j : ℕ, c*(j+1) ≤ width α n → Cloud n (width α n) r j (2^(c*(j+1)+l))

theorem dense_cloud_one (hα : 0<α) (hl : α<1) : CloudAt α 1 := by
  obtain ⟨l,_,hh⟩ := wide hα
  refine ⟨2,l+1,by decide,?_⟩
  filter_upwards [hh,linear_margin (sub_pos.mpr hl) 1] with n hn hu
  have hm : width α n + 1 ≤ n := by
    have hv : (width α n:ℝ)+1 ≤ n := by linarith only [width_upper hα n,hu]
    exact_mod_cast hv
  cases n with
  | zero => omega
  | succ n =>
    intro j hj
    rw [mul_comm] at hn
    exact cloud_one hj (by omega) ((Nat.le_succ _).trans hn)
      (Nat.pow_le_pow_right (by decide) (by omega))

end Coherent.Quotients.Fusion

end QGCT.Masking
