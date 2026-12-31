module

public import QGCT.Masking.QueryVectorGLBalance

/-!
# Compatible calibrated and ordered families with uniform label counts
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

variable {x y δ u a : ℝ}

theorem adjusted_bundle [NeZero j] (hm : 4*j≤m) (hp : j+p≤m) (hn : (4+(l+1))*j+p≤n)
    (hu : n≤4*j+l*m+(j+p)) (hx : 0≤x) (he : x*(2:ℝ)^((4+(l+1))*j)/2^n ≤ ε)
    (hy : y/(2:ℝ)^p≤δ) :
    ∃ J : Encoder n j, Bundle m x ε y δ J ∧ J.Adjusts 3 ∧ Nonempty (Sheets J ((4+l)*j)) := by
  rw [← add_assoc,Nat.succ_mul (4+l) j] at hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+p≤n by omega)
  rw [hk,add_comm (j+p) k] at hu hn he ⊢
  obtain ⟨J,hJ,⟨C⟩⟩ := sheeted_sparse (l:=l) hm (by omega : (4+l)*j≤k) (by omega)
  have hl : l+1 ≤ k+(j+p) := by
    have h' := Nat.le_mul_of_pos_right (4+l) (NeZero.pos j)
    omega
  rw [show (4+l)*j = (3+l)*j+j by ring]
  exact ⟨J.extend p,⟨(hJ.extend hp).shared,(hJ.extend hp).overhead (by omega) hl,
    compare_guard hJ hp hx he hy⟩,(hJ.extend hp).adjusts,⟨C.extend p⟩⟩

theorem adjusted_universal (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b) (hu : 0<u) (ha : 0<a)
    (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ τ : ℝ, ∃ l : ℕ, 0<γ ∧ 0<τ ∧ ∀ᶠ n in atTop, ∃ J : Encoder n (width γ n),
      Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J ∧
      J.Adjusts 3 ∧ Nonempty (Sheets J ((4+l)*width γ n)) ∧
      ((4+l)*width γ n + width γ n)+width τ n ≤ n := by
  obtain ⟨l,_,hL⟩ := wide hα
  obtain ⟨β,γ,τ,hβ,hγ,hτ,hr',hs',h₁,h₂,h₃⟩ := rates hα hl hr hs l
  refine ⟨γ,τ,l,hγ,hβ.trans hτ,?_⟩
  filter_upwards [hL,width_lower hγ 1,fill (hβ.trans hτ) (by positivity) hr',
    fill hβ (by positivity) hs'] with n hn hj hf ht
  let _ : NeZero (width γ n) := ⟨by omega⟩
  have hm : 4*width γ n ≤ width α n := by
    apply Nat.le_floor
    push_cast
    linarith only [width_upper hγ n,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) n)]
  have hp := allowance_width (k:=1) hβ hγ (by simpa using h₂) n
  rw [one_mul] at hp
  have hx := (allowance_width (hβ.trans hτ) hγ h₃ n).trans (within le_rfl n)
  have hh : width β n ≤ width τ n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hτ.le (by positivity))
  rw [mul_comm] at hn
  obtain ⟨J,hJ,had,hC⟩ := adjusted_bundle hm hp ((Nat.add_le_add_left hh _).trans hx)
    (by omega) (by positivity) (charged_width hb hf hx)
    (show u^n/(2:ℝ)^width β n ≤ 1/a^n by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
      exact ht)
  rw [← add_assoc,Nat.succ_mul] at hx
  exact ⟨J,hJ,had,hC,hx⟩

theorem universal_balanced {a u : ℝ} (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b)
    (hu : 0<u) (ha : 0<a) (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ : ℝ, ∃ l : ℕ, 0<γ ∧
      ∀ β κ : ℝ, 0<κ → 2*κ<β → β<γ → ∃ η ξ : ℝ, κ<η ∧ 2*η<β ∧ 0<ξ ∧
        ∀ C : ℕ, ∀ᶠ n in atTop, let j := width γ n
          ∃ J : Encoder n j, Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J ∧
            J.Adjusts 3 ∧ Systems J (2^width η n) (2^width κ n) (width β n) C ∧
            Panels J ((4+l)*j) (2^width η n) (2^width κ n) (width β n) (width ξ n) := by
  obtain ⟨γ,τ,l,hγ,hτ,hJ⟩ := adjusted_universal hα hl hv hb hu ha hr hs
  refine ⟨γ,l,hγ,fun β κ hκ hβ hβ' => ?_⟩
  obtain ⟨η,he,hη⟩ := exists_between (show κ<β/2 by linarith)
  have hm : 2*η<β := by linarith
  let ξ := min τ ((γ-β)/4)
  have hξ : 0<ξ := lt_min hτ (by linarith)
  have hξ' : 4*ξ+β≤γ := by linarith only [show ξ≤(γ-β)/4 from min_le_right ..]
  refine ⟨η,ξ,he,hm,hξ,fun C => ?_⟩
  filter_upwards [hJ,systems_eventually hκ he hm hβ' C,
    panels_eventually hκ he hm hξ hξ'] with n hn hh ht
  obtain ⟨J,hJ,had,⟨D⟩,hd⟩ := hn
  have hx : width ξ n ≤ width τ n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
  exact ⟨J,hJ,had,hh J,ht _ J D (by omega)⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
