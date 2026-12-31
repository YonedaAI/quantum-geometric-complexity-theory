module

public import QGCT.Masking.QueryVectorRecordRoom

/-!
# Simultaneous families with separation on every tensor line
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
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

variable {r : ℕ} {E : Encoder n j} {U V : Payload j} {π σ : BooleanFunction j}
set_option synthInstance.maxSize 2048

variable {t : ℕ} {T : Fin (m+1) → Payload j}

abbrev Family (E : Encoder n j) (t k r : ℕ) (T : Fin (m+1) → Payload j) :=
  Supplement E.embed t r (allTest (k:=k) (d:=t) E) T

theorem Family.transfer (hT : Family E t k r T) : TransferFamily E t r T :=
  ⟨hT.toLadder,fun a b h C => hT.extra a b h (.inl C)⟩

theorem Family.separated (hT : Family E t k r T) {a b : Fin (m+1)} (he : b<a) :
    Separated E k r (T a) (T b) := fun C => hT.extra a b he (.inr C)

theorem family (J : Encoder n j) (hj : 2≤j) (he : l+1≤j)
    (hs : reserve n k ≤ t) (hc : conflictCost n j t ≤ 2^l)
    (hr : (j-l+2)*2^(l+1) ≤ 2^j) (hl : 0<l) :
    ∃ T : Fin (2^dimension j l+1) → Payload j, Family J t k (2^(l+1)) T := by
  apply supplement _ (by omega) (Nat.pow_le_pow_right (by decide) he)
    (l:=j-(l+1)) _ (all_half J) (all_count J.width_le hs) _ le_rfl
  · rw [← pow_add,Nat.sub_add_cancel he]
  rw [show j-(l+1)+2 = j-l+1 by omega,dimension]
  have hh := Nat.sub_add_cancel hr
  have hp : 1<2^l := Nat.one_lt_two_pow hl.ne'
  rw [show (j-l+2)*2^(l+1) = (j-l+1)*2^(l+1)+2*2^l by ring] at hh ⊢
  omega

variable {κ η : ℝ}

theorem reserve_room (hκ : 0<κ) (he : κ<η) :
    ∀ᶠ n in atTop, reserve n (2^width κ n) ≤ 2^width η n := by
  filter_upwards [exponential_room (sub_pos.mpr he)
    (show PolynomiallyBounded (fun n => 8*(n+2)*(n+3)) by fun_prop)] with n hn
  have hp : 1≤(2:ℕ)^width κ n := Nat.one_le_pow _ _ (by decide)
  apply le_trans (b:=8*(n+2)*(n+3)*2^width κ n)
  · rw [reserve,mul_assoc (8*(n+2))]
    exact Nat.mul_le_mul_left _ (by nlinarith only [hp,Nat.mul_le_mul_left n hp])
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (split_width hκ he n |>.trans' (by omega))

structure Systems (J : Encoder n j) (t k l C : ℕ) : Prop extends Transfers J t l C where
  small_budget : 6*(j+1)≤k
  all_lines : ∃ T : Fin (2^dimension j l+1) → Payload j, Family J t k (2^(l+1)) T

theorem systems_eventually (hκ : 0<κ) (he : κ<η) (hb : 2*η<β) (hγ : β<γ) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ J : Encoder n (width γ n),
      Systems J (2^width η n) (2^width κ n) (width β n) C := by
  have hβ : 0<β := by linarith
  have hη := hκ.trans he
  filter_upwards [transfers_eventually hη hb hγ C,
    families_eventually hκ (show 2*κ<β by linarith) hγ C,
    reserve_room hκ he,conflict_room hη hb,room hβ hγ 1,
    width_lower (sub_pos.mpr hγ) 1,width_lower hβ 1] with n hf hk hs ht hr hh hp
  intro J
  have hj := J.width_le
  have hw := split_width hβ hγ n
  have ha := split_width hη (show η<γ by linarith) n
  refine ⟨hf J,(hk J).budget,
    family J (hf J).width (by omega) hs (ht _ hj (by omega)) ?_ hp⟩
  simpa using hr _ rfl hj

theorem universal_systems {a u : ℝ} (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b)
    (hu : 0<u) (ha : 0<a) (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ : ℝ, 0<γ ∧ ∀ β κ : ℝ, 0<κ → 2*κ<β → β<γ → ∃ η : ℝ, κ<η ∧ 2*η<β ∧
      ∀ C : ℕ, ∀ᶠ n in atTop, let j := width γ n
        ∃ J : Encoder n j, Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J ∧
          Systems J (2^width η n) (2^width κ n) (width β n) C := by
  obtain ⟨γ,hγ,hJ⟩ := universal hα hl hv hb hu ha hr hs
  refine ⟨γ,hγ,fun β κ hκ hβ hβ' => ?_⟩
  obtain ⟨η,he,hη⟩ := exists_between (show κ<β/2 by linarith)
  have hm : 2*η<β := by linarith
  refine ⟨η,he,hm,fun C => ?_⟩
  filter_upwards [hJ,systems_eventually hκ he hm hβ' C] with n hn hh
  obtain ⟨J,hJ⟩ := hn
  exact ⟨J,hJ,hh J⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
