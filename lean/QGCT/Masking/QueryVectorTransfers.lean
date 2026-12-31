module

public import QGCT.Masking.QueryVectorSeparationFamily

/-!
# Simultaneous separation under pairwise changes of basis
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
variable {r : ℕ} {E : Encoder n j} {T : Fin (m+1) → Payload j}
    {a b : Fin (m+1)} {π σ : BooleanFunction j}

set_option synthInstance.maxSize 1024

abbrev TransferFamily (E : Encoder n j) (k r : ℕ) (T : Fin (m+1) → Payload j) :=
  Supplement E.embed k r (reference (k:=k) E) T

theorem TransferFamily.separate (hT : TransferFamily E k r T) (he : b<a) :
    DistinctFrom E k r (T a) (T b) := hT.extra a b he

theorem finite_transfers (J : Encoder n j) (hj : 2≤j) (he : l+1≤j)
    (hc : conflictCost n j k ≤ 2^l) (hr : (j-l+2)*2^(l+1) ≤ 2^j) (hl : 0<l) :
    ∃ T : Fin (2^dimension j l+1) → Payload j, TransferFamily J k (2^(l+1)) T := by
  apply supplement _ (by omega) (Nat.pow_le_pow_right (by decide) he)
    (l:=j-(l+1)) _ (reference_half J)
    ((reference_count ..).trans (Nat.pow_le_pow_right (by decide)
      (reference_le J.width_le))) _ le_rfl
  · rw [← pow_add,Nat.sub_add_cancel he]
  rw [show j-(l+1)+2 = j-l+1 by omega,dimension]
  have hh := Nat.sub_add_cancel hr
  have hp : 1<2^l := Nat.one_lt_two_pow hl.ne'
  rw [show (j-l+2)*2^(l+1) = (j-l+1)*2^(l+1)+2*2^l by ring] at hh ⊢
  omega

variable {κ : ℝ}

structure Transfers (J : Encoder n j) (k l C : ℕ) : Prop extends Families J k l C where
  separate : ∃ T : Fin (2^dimension j l+1) → Payload j, TransferFamily J k (2^(l+1)) T

theorem transfers_eventually (hκ : 0<κ) (hb : 2*κ<β) (hγ : β<γ) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ J : Encoder n (width γ n),
      Transfers J (2^width κ n) (width β n) C := by
  have hβ : 0<β := by linarith
  filter_upwards [families_eventually hκ hb hγ C,conflict_room hκ hb,room hβ hγ 1,
    width_lower (sub_pos.mpr hγ) 1,width_lower hβ 1] with n hf ht hr hh hp
  intro J
  have hj := J.width_le
  have hw := split_width hβ hγ n
  have ha := split_width hκ (show κ<γ by linarith) n
  refine ⟨hf J,finite_transfers J (hf J).width (by omega) (ht _ hj (by omega)) ?_ hp⟩
  simpa using hr _ rfl hj

theorem universal_transfers {a b u : ℝ} (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b)
    (hu : 0<u) (ha : 0<a) (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ : ℝ, 0<γ ∧ ∀ β κ : ℝ, 0<κ → 2*κ<β → β<γ → ∀ C : ℕ,
      ∀ᶠ n in atTop, let j := width γ n
        ∃ J : Encoder n j, Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J ∧
          Transfers J (2^width κ n) (width β n) C := by
  obtain ⟨γ,hγ,hJ⟩ := universal hα hl hv hb hu ha hr hs
  refine ⟨γ,hγ,fun β κ hκ hβ hβ' C => ?_⟩
  filter_upwards [hJ,transfers_eventually hκ hβ hβ' C] with n hn hh
  obtain ⟨J,hJ⟩ := hn
  exact ⟨J,hJ,hh J⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
