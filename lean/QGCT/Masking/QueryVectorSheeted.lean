module

public import QGCT.Masking.QueryVectorSheets

/-!
# A sparse encoder with uniform read fibres at every large width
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

variable {x y δ u a : ℝ}

theorem sheeted_sparse [NeZero j] (hm : 4*j≤m) (hn : (4+l)*j≤n) (hu : n≤4*j+l*m) :
    ∃ J : Encoder n j, Sparse m l J ∧ Nonempty (Sheets J ((3+l)*j)) := by
  induction l generalizing n with
  | zero =>
    simp only [zero_mul,add_zero] at hn hu
    rw [show n=3*j+j by omega]
    obtain ⟨B,hB⟩ := exists_power_word j
    exact ⟨_,sparse_seed hB hm,⟨Sheets.seed B⟩⟩
  | succ l ih =>
    rw [← add_assoc,Nat.succ_mul] at hn
    rw [Nat.succ_mul l m] at hu
    have hm' : (4+l)*j ≤ 4*j+l*m := by
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    let p := min (m-j) (n-(4+l)*j-j)
    have hp : j+p≤m := by unfold p;omega
    have hl : (4+l)*j≤n-(j+p) := by unfold p;omega
    have ht : n-(j+p)≤4*j+l*m := by unfold p;omega
    obtain ⟨J,hJ,⟨C⟩⟩ := ih hl ht
    have hh := hJ.extend hp
    have he : n-(j+p)+(j+p)=n := by unfold p;omega
    rw [← add_assoc (3:ℕ),Nat.succ_mul]
    exact he ▸ (show ∃ J : Encoder (n-(j+p)+(j+p)) j, Sparse m (l+1) J ∧
      Nonempty (Sheets J ((3+l)*j+j)) from ⟨_,hh,⟨C.extend p⟩⟩)

theorem sheeted_bundle [NeZero j] (hm : 4*j≤m) (hp : j+p≤m) (hn : (4+(l+1))*j+p≤n)
    (hu : n≤4*j+l*m+(j+p)) (hx : 0≤x) (he : x*(2:ℝ)^((4+(l+1))*j)/2^n ≤ ε)
    (hy : y/(2:ℝ)^p≤δ) :
    ∃ J : Encoder n j, Bundle m x ε y δ J ∧ Nonempty (Sheets J ((4+l)*j)) := by
  rw [← add_assoc,Nat.succ_mul (4+l) j] at hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+p≤n by omega)
  rw [hk,add_comm (j+p) k] at hu hn he ⊢
  obtain ⟨J,hJ,⟨C⟩⟩ := sheeted_sparse (l:=l) hm (by omega : (4+l)*j≤k) (by omega)
  have hl : l+1 ≤ k+(j+p) := by
    have h' := Nat.le_mul_of_pos_right (4+l) (NeZero.pos j)
    omega
  rw [show (4+l)*j = (3+l)*j+j by ring]
  exact ⟨J.extend p,⟨(hJ.extend hp).shared,(hJ.extend hp).overhead (by omega) hl,
    compare_guard hJ hp hx he hy⟩,⟨C.extend p⟩⟩

theorem sheeted_universal (hα : 0<α) (hl : α<1) (hv : 0<v) (hb : 0<b) (hu : 0<u) (ha : 0<a)
    (hr : v*b<2) (hs : u*a<(2:ℝ)^α) :
    ∃ γ τ : ℝ, ∃ l : ℕ, 0<γ ∧ 0<τ ∧ ∀ᶠ n in atTop, ∃ J : Encoder n (width γ n),
      Bundle (width α n) (v^n) (1/b^n) (u^n) (1/a^n) J ∧
      Nonempty (Sheets J ((4+l)*width γ n)) ∧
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
  obtain ⟨J,hJ,hC⟩ := sheeted_bundle hm hp ((Nat.add_le_add_left hh _).trans hx)
    (by omega) (by positivity) (charged_width hb hf hx)
    (show u^n/(2:ℝ)^width β n ≤ 1/a^n by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
      exact ht)
  rw [← add_assoc,Nat.succ_mul] at hx
  exact ⟨J,hJ,hC,hx⟩



end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
