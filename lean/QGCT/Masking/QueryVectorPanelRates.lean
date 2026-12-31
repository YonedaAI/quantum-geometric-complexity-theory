module

public import QGCT.Masking.QueryVectorPanelRange

/-!
# Large calibrated families at every pair of admissible exponents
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

open Tilt
variable {κ η τ ξ : ℝ}

structure Panels (E : Encoder n j) (w d k l h : ℕ) : Prop where
  active : w+j+h ≤ n
  enough : 0<h
  large : l+3*h+4≤j
  access : 6*(j+1)≤k
  family : ∃ (C : Sheets E w) (M : Finset (BitString j))
      (T : Fin (2^(2^l)+1) → Payload j),
    Spread C M d k (2^h-1) (tuned j h) T

theorem panels {E : Encoder n j} {h : ℕ} (C : Sheets E w)
    (hs : reserve n k ≤ d) (hk : 6*(j+1)≤k)
    (ht : conflictCost n j d ≤ 2^l) (hw : w+2≤2^l)
    (hh : 0<h) (hj : l+3*h+4≤j) (he : w+j+h≤n) :
    Panels E w d k l h := by
  refine ⟨he,hh,hj,hk,?_⟩
  have hf : span (2^h-1) (tuned j h) ≤ #(univ : Finset (BitString j)) := by
    rw [card_univ,rows]
    exact (calibrate h (by omega : 3*h+2 ≤ j)).fits
  obtain ⟨M,_,hM⟩ := exists_subset_card_eq hf
  have hh' := tuned_lower hh hj
  obtain ⟨T,hT⟩ := spread (l:=2^l) C (by omega) hM hs (by omega)
  exact ⟨C,M,T,hT⟩

theorem panels_eventually (hκ : 0<κ) (hη : κ<η) (hβ : 2*η<β)
    (hξ : 0<ξ) (hg : 4*ξ+β≤γ) :
    ∀ᶠ n in atTop, ∀ w, ∀ E : Encoder n (width γ n), ∀ _ : Sheets E w,
      w+width γ n+width ξ n ≤ n →
        Panels E w (2^width η n) (2^width κ n) (width β n) (width ξ n) := by
  have he := hκ.trans hη
  have hb : 0<β := by linarith
  filter_upwards [reserve_room hκ hη,conflict_room he hβ,
    exponential_room hb (show PolynomiallyBounded (fun n => n+2) by fun_prop),
    exponential_room hκ (show PolynomiallyBounded (fun n => 6*(n+1)) by fun_prop),
    width_lower hξ 4] with n hs ht hw hk hh
  intro w E C h
  have hj := E.width_le
  have ht' := split_width he (show η<γ by linarith) n
  have hv := allowance_width (k:=4) hb hξ (show ((4:ℕ):ℝ)*ξ+β≤γ by simpa using hg) n
  exact panels C hs (by omega) (ht _ hj (by omega)) (by omega) (by omega) (by omega) h

theorem universal_panels {a u : ℝ} (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b)
    (hu : 0<u) (ha : 0<a) (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ : ℝ, ∃ l : ℕ, 0<γ ∧
      ∀ β κ : ℝ, 0<κ → 2*κ<β → β<γ → ∃ η ξ : ℝ, κ<η ∧ 2*η<β ∧ 0<ξ ∧
        ∀ C : ℕ, ∀ᶠ n in atTop, let j := width γ n
          ∃ J : Encoder n j, Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J ∧
            Systems J (2^width η n) (2^width κ n) (width β n) C ∧
            Panels J ((4+l)*j) (2^width η n) (2^width κ n) (width β n) (width ξ n) := by
  obtain ⟨γ,τ,l,hγ,hτ,hJ⟩ := sheeted_universal hα hl hv hb hu ha hr hs
  refine ⟨γ,l,hγ,fun β κ hκ hβ hβ' => ?_⟩
  obtain ⟨η,he,hη⟩ := exists_between (show κ<β/2 by linarith)
  have hm : 2*η<β := by linarith
  let ξ := min τ ((γ-β)/4)
  have hξ : 0<ξ := lt_min hτ (by linarith)
  have hξ' : 4*ξ+β≤γ := by linarith only [show ξ≤(γ-β)/4 from min_le_right ..]
  refine ⟨η,ξ,he,hm,hξ,fun C => ?_⟩
  filter_upwards [hJ,systems_eventually hκ he hm hβ' C,
    panels_eventually hκ he hm hξ hξ'] with n hn hh ht
  obtain ⟨J,hJ,⟨D⟩,hd⟩ := hn
  have hx : width ξ n ≤ width τ n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
  exact ⟨J,hJ,hh J,ht _ J D (by omega)⟩

theorem budget_eventually (hξ : 0<ξ) (d r : ℕ) {c : ℕ} (hc : 0<c) :
    ∀ᶠ n in atTop, Budget (width ξ n) d r c := by
  filter_upwards [width_lower hξ (d+2+2*d^r*c*r*(d+2))] with n hn
  have hx : width ξ n < 2^width ξ n := Nat.lt_two_pow_self
  exact ⟨hc,by omega,.inl (by omega)⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
