module

public import QGCT.Masking.QueryVectorRedundancy

/-!
# Almost full dimension under all measurements and all balanced cheap decoders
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

variable {κ : ℝ}

theorem room (hβ : 0<β) (hγ : β<γ) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ j, j=width γ n → j≤n →
      C*((j-width β n+2)*2^(width β n+1)) ≤ 2^j := by
  filter_upwards [exponential_room (sub_pos.mpr hγ)
    (show PolynomiallyBounded (fun n => C*(n+2)*2) by fun_prop)] with n hn
  intro j hj he
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) ((split_width hβ hγ n).trans_eq hj.symm))
  rw [pow_succ',pow_add,mul_comm ((2:ℕ)^width β n),← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((show C*(j-width β n+2)*2≤C*(n+2)*2 by gcongr;omega).trans hn)

theorem close_dimension (hβ : 0<β) (hγ : β<γ) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ _J : Encoder n (width γ n),
      let j := width γ n
      C*(2^j-dimension j (width β n)) ≤ 2^j := by
  filter_upwards [room hβ hγ C] with n hn
  intro J j
  apply le_trans _ (hn j rfl J.width_le)
  exact Nat.mul_le_mul_left _ (by unfold dimension;omega)

theorem bounds_eventually (hκ : 0<κ) (hb : 3*κ<β) (hγ : β<γ) :
    ∀ᶠ n in atTop, ∀ J : Encoder n (width γ n),
      Bounds J.embed (2^width κ n) (width β n) := by
  have hβ : 0<β := by linarith
  filter_upwards [count_room hκ hb,exponential_room hκ
    (show PolynomiallyBounded (fun n => 6*(n+1)) by fun_prop),room hβ hγ 1,
    width_lower (sub_pos.mpr hγ) 1] with n hc hk hr hh
  intro J
  have hj := J.width_le
  have hw := split_width hβ hγ n
  apply dimensions (Function.LeftInverse.injective J.section_id) (by omega) (hc _ hj)
    ((Nat.mul_le_mul_left 6 (Nat.succ_le_succ hj)).trans hk)
  simpa using hr _ rfl hj

/-- The exact three-site family supports an affine subfamily with
almost all the dimensions of a Boolean truth table on the hidden face.
The same comparison works for every admitted dimension and edit radius. -/
theorem universal_spaces (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b) (hu : 0<u)
    (ha : 0<a) (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ : ℝ, 0<γ ∧ ∀ β κ : ℝ, 0<κ → 3*κ<β → β<γ → ∀ C : ℕ,
      ∀ᶠ n in atTop, let j := width γ n
        let l := width β n
        ∃ J : Encoder n j, Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J ∧
          Bounds J.embed (2^width κ n) l ∧
          C*(2^j-dimension j l) ≤ 2^j := by
  obtain ⟨γ,hγ,hJ⟩ := universal hα hl hv hb hu ha hr hs
  refine ⟨γ,hγ,fun β κ hκ hβ hβ' C => ?_⟩
  filter_upwards [hJ,bounds_eventually hκ hβ hβ',close_dimension
    (by linarith : 0<β) hβ' C] with n hn hc hh
  obtain ⟨J,hJ⟩ := hn
  exact ⟨J,hJ,hc J,hh J⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
