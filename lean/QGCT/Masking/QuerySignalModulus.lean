module

public import QGCT.Masking.QuerySignalStack

/-!
# The exact uniform modulus for powers of a real sign average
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

theorem nonnegative_modulus {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hxy : y ≤ x)
    (h : x-y ≤ δ) (hd : δ ≤ 1) (c : ℕ) : x^c-y^c ≤ 1-(1-δ)^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    calc
      _ = (x-y)*x^c + y*(x^c-y^c) := by ring
      _ ≤ (x-y)*1 + y*(1-(1-δ)^c) := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (hy.trans hxy) hx) (sub_nonneg.mpr hxy))
        (mul_le_mul_of_nonneg_left ih hy)
      _ ≤ (x-y)*1 + (1-(x-y))*(1-(1-δ)^c) := by
        have hh : 0 ≤ δ := le_trans (sub_nonneg.mpr hxy) h
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hx])
          (sub_nonneg.mpr (pow_le_one₀ (by linarith only [hd]) (by linarith only [hh]))))
      _ = 1 - (1-(x-y))*(1-δ)^c := by ring
      _ ≤ 1 - (1-δ)*(1-δ)^c :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left h _)
          (pow_nonneg (sub_nonneg.mpr hd) _)) _
      _ = _ := by rw [pow_succ']

theorem power_modulus {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : |x-y| ≤ δ) (hd : δ ≤ 1) (c : ℕ) : |x^c-y^c| ≤ 1-(1-δ)^c := by
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hy
  have hh := abs_le.mp h
  have positive (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (hu' : u≤1) (hv' : v≤1)
      (huv : |u-v| ≤ δ) : |u^c-v^c| ≤ 1-(1-δ)^c := by
    rcases le_total v u with hvu|huv'
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _))]
      exact nonnegative_modulus hu' hv hvu (abs_le.mp huv).2 hd c
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu huv' _))]
    exact nonnegative_modulus hv' hu huv' (by linarith only [(abs_le.mp huv).1]) hd c
  by_cases hp : 0≤x ∧ 0≤y
  · exact positive x y hp.1 hp.2 h₁.2 h₂.2 h
  by_cases hn : x≤0 ∧ y≤0
  · have he := positive (-x) (-y) (by linarith only [hn.1]) (by linarith only [hn.2])
      (by linarith only [h₁.1]) (by linarith only [h₂.1])
      (by rw [neg_sub_neg,abs_sub_comm]; exact h)
    rwa [neg_pow x,neg_pow y,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at he
  have hv : |x| + |y| ≤ δ := by
    rcases le_total 0 x with h₁|h₁
    · have h₂ := not_le.mp fun he => hp ⟨h₁,he⟩
      rw [abs_of_nonneg h₁,abs_of_nonpos h₂.le]
      linarith only [hh.2]
    have h₂ := not_le.mp fun he => hn ⟨h₁,he⟩
    rw [abs_of_nonpos h₁,abs_of_nonneg h₂.le]
    linarith only [hh.1]
  cases c with
  | zero => simp
  | succ c =>
    apply (abs_sub ..).trans
    rw [abs_pow,abs_pow]
    have hu (z : ℝ) (hz : |z|≤1) : |z|^(c+1) ≤ |z| :=
      pow_le_of_le_one (abs_nonneg _) hz (Nat.succ_ne_zero _)
    have hδ : 0≤δ := (abs_nonneg _).trans h
    have ht : (1-δ)^(c+1) ≤ 1-δ := pow_le_of_le_one (sub_nonneg.mpr hd) (sub_le_self 1 hδ) (Nat.succ_ne_zero c)
    exact (add_le_add (hu _ hx) (hu _ hy)).trans (hv.trans (by linarith only [ht]))

end Coherent.Quotients.Fusion

end QGCT.Masking
