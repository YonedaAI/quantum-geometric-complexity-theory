module

public import QGCT.Masking.QueryVectorBundle

/-!
# The simultaneous third-order obstruction with two independent exponential budgets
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

variable {u a τ : ℝ}

/-- Widths of the last hidden switch and the free payload. The number
of earlier switches depends only on the derivative width fraction. -/
theorem rates (hα : 0<α) (hl : α<1) (hr : v*b<2) (hs : u*a<(2:ℝ)^α) (l : ℕ) :
    ∃ β γ τ : ℝ, 0<β ∧ 0<γ ∧ β<τ ∧ v*b<(2:ℝ)^τ ∧ u*a<(2:ℝ)^β ∧
      4*γ≤α ∧ γ+β≤α ∧ ((4+(l+1):ℕ):ℝ)*γ+τ≤1 := by
  obtain ⟨β,hβ,hβ',hs'⟩ := between_rates hα hs
  obtain ⟨τ,hτ,hτ',hr'⟩ := between_rates (hβ'.trans hl)
    (show v*b < (2:ℝ)^(1:ℝ) by simpa using hr)
  let c : ℝ := (4+(l+1):ℕ)
  have hc : 0<c := by unfold c;positivity
  have hp : 0 < min (α/4) (min (α-β) ((1-τ)/c)) :=
    lt_min (by positivity) (lt_min (sub_pos.mpr hβ') (div_pos (sub_pos.mpr hτ') hc))
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hγ'
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
  exact ⟨β,γ,τ,hβ,hγ,hτ,hr',hs',by linarith only [h₁],by linarith only [h₂],
    show c*γ+τ≤1 by linarith only [(lt_div_iff₀ hc).mp h₃]⟩

theorem universal (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b) (hu : 0<u) (ha : 0<a)
    (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ : ℝ, 0<γ ∧ ∀ᶠ n in atTop, ∃ J : Encoder n (width γ n),
      Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J := by
  obtain ⟨l,_,hL⟩ := wide hα
  obtain ⟨β,γ,τ,hβ,hγ,hτ,hr',hs',h₁,h₂,h₃⟩ := rates hα hl hr hs l
  refine ⟨γ,hγ,?_⟩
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
  apply bundle hm hp ((Nat.add_le_add_left hh _).trans hx) (by omega) (by positivity)
    (charged_width hb hf hx)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  exact ht

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
