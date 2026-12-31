module

public import QGCT.Masking.QueryVectorSpace

/-!
# Finite lower and upper bounds for the loss of dimension at exponential radii
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

variable {r : ℕ} {φ : BitString j → BitString n}
    {L : Set (BooleanFunction j)} {π : BooleanFunction j} {U : Payload j}
    {T : BitString d → Payload j} {J : Encoder n j}

/-- An almost full dimension. Here 2^(l+1) is the permitted edit radius. -/
def dimension (j l : ℕ) := 2^j - (j-l+2)*2^(l+1)

def Bounds (φ : BitString j → BitString n) (k l : ℕ) :=
  Feasible φ k (2^(l+1)) (dimension j l) ∧
    ∀ d, Feasible φ k (2^(l+1)) d → d+(j-l)*2^l ≤ 2^j

theorem dimensions (hφ : Function.Injective φ) (he : l+1≤j)
    (hm : classExponent j k+(n+1+classExponent n k) ≤ 2^(l+1))
    (hk : 6*(j+1)≤k) (hc : (j-l+2)*2^(l+1) ≤ 2^j) : Bounds φ k l := by
  refine ⟨lower_dimension hφ (by omega) hm he ?_, fun _ h =>
    h.upper hφ (by omega) hk (by omega)⟩
  rw [dimension,show j-(l+1)+3=j-l+2 by omega, Nat.sub_add_cancel hc]

theorem Encoder.width_le (J : Encoder n j) : j≤n := by
  have hh := Fintype.card_le_of_injective J.embed (Function.LeftInverse.injective J.section_id)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  simpa [BitString] using hh

theorem exponential_room (hβ : 0<β) (hD : PolynomiallyBounded D) :
    ∀ᶠ n in atTop, D n ≤ 2^width β n := by
  have hr : 1 < (2:ℝ)^β := Real.one_lt_rpow (by norm_num) hβ
  obtain ⟨z,hz,hz'⟩ := exists_between hr
  filter_upwards [Dense.growth hD zero_lt_one hz,fill hβ (zero_lt_one.trans hz) hz'] with n hn hh
  exact_mod_cast (show (D n:ℝ) ≤ 2^width β n by simpa using hn.trans hh)

theorem split_width (hβ : 0<β) (h : β<γ) (n : ℕ) :
    width β n + width (γ-β) n ≤ width γ n := by
  simpa using allowance_width (k:=1) (sub_pos.mpr h) hβ (by simp) n

variable {κ : ℝ}

theorem count_room (hκ : 0<κ) (he : 3*κ<β) :
    ∀ᶠ n in atTop, ∀ j≤n, let k := 2^width κ n
      classExponent j k+(n+1+classExponent n k) ≤ 2^(width β n+1) := by
  have hc : PolynomiallyBounded (fun n => 289*(n+2)^3 + (n+1+289*(n+2)^3)) := by fun_prop
  filter_upwards [exponential_room (sub_pos.mpr he) hc] with n hn
  intro j hj k
  have hk : 0<k := by unfold k; positivity
  have hh (a : ℕ) (ha : a≤n) : classExponent a k ≤ 289*(n+2)^3*k^3 := by
    apply (classExponent_le a k).trans
    rw [mul_assoc 289,← mul_pow]
    gcongr
    nlinarith
  apply (Nat.add_le_add (hh j hj) (Nat.add_le_add
    (Nat.le_mul_of_pos_right (n+1) (show 0<k^3 by positivity)) (hh n le_rfl))).trans
  rw [← add_mul,← add_mul]
  apply (Nat.mul_le_mul_right _ hn).trans
  unfold k
  rw [← pow_mul,← pow_add]
  have hw := allowance_width (k:=3) (sub_pos.mpr he) hκ
    (show ((3:ℕ):ℝ)*κ+(β-3*κ)≤β by push_cast;linarith) n
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm (width κ n),add_comm]
  omega

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
