module

public import QGCT.Masking.QueryVectorQuadratic

/-!
# Almost full families with all-field separation at a quadratic counting threshold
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

/-- Common parameters for a binary linear family and an ordered family
over all fields, both with the same comparison and error tolerance. -/
structure Families (J : Encoder n j) (k l C : ℕ) : Prop where
  width : 2≤j
  budget : 6*(j+1)≤k
  affine : Bounds J.embed k l
  ordered : ∃ U : Fin (2^dimension j l+1) → Payload j, Ladder J.embed k (2^(l+1)) U
  near_full : C*(2^j-dimension j l) ≤ 2^j

theorem finite_families (J : Encoder n j) (hj : 2≤j) (he : l+1≤j)
    (hc : conflictCost n j k ≤ 2^l)
    (ht : classExponent j k+(n+1+classExponent n k) ≤ 2^l)
    (hk : 6*(j+1)≤k) (hr : (j-l+2)*2^(l+1) ≤ 2^j)
    (C : ℕ) (hu : C*(2^j-dimension j l) ≤ 2^j) : Families J k l C := by
  refine ⟨hj,hk,dimensions (Function.LeftInverse.injective J.section_id)
    he (ht.trans (Nat.pow_le_pow_right (by decide) (by omega))) hk hr,?_,hu⟩
  apply ladder _ (by omega) (Nat.pow_le_pow_right (by decide) he)
    (l:=j-(l+1)) _ _ le_rfl
  · rw [← pow_add,Nat.sub_add_cancel he]
  rw [show j-(l+1)+2 = j-l+1 by omega,dimension]
  have hh := Nat.sub_add_cancel hr
  have hp : 0<2^l := by positivity
  rw [show (j-l+2)*2^(l+1) = (j-l+1)*2^(l+1)+2*2^l by ring] at hh ⊢
  omega

theorem families_eventually (hκ : 0<κ) (hb : 2*κ<β) (hγ : β<γ) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ J : Encoder n (width γ n),
      Families J (2^width κ n) (width β n) C := by
  have hβ : 0<β := by linarith
  have hg : 0<γ := by linarith
  filter_upwards [class_room hκ hb,conflict_room hκ hb,exponential_room hκ
    (show PolynomiallyBounded (fun n => 6*(n+1)) by fun_prop),room hβ hγ 1,
    width_lower (sub_pos.mpr hγ) 1,width_lower hg 2,close_dimension hβ hγ C]
    with n hc ht hk hr hh hf hu
  intro J
  have hj := J.width_le
  have hw := split_width hβ hγ n
  have ha := split_width hκ (show κ<γ by linarith) n
  apply finite_families J hf (by omega) (ht _ hj (by omega)) (hc _ hj (by omega))
    ((Nat.mul_le_mul_left 6 (Nat.succ_le_succ hj)).trans hk) _ C (hu J)
  simpa using hr _ rfl hj

theorem universal_families (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b) (hu : 0<u)
    (ha : 0<a) (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ : ℝ, 0<γ ∧ ∀ β κ : ℝ, 0<κ → 2*κ<β → β<γ → ∀ C : ℕ,
      ∀ᶠ n in atTop, let j := width γ n
        ∃ J : Encoder n j, Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J ∧
          Families J (2^width κ n) (width β n) C := by
  obtain ⟨γ,hγ,hJ⟩ := universal hα hl hv hb hu ha hr hs
  refine ⟨γ,hγ,fun β κ hκ hβ hβ' C => ?_⟩
  filter_upwards [hJ,families_eventually hκ hβ hβ' C] with n hn hh
  obtain ⟨J,hJ⟩ := hn
  exact ⟨J,hJ,hh J⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
