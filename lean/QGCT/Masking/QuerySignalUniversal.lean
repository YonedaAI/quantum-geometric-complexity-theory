module

public import QGCT.Masking.QuerySignalPool

/-!
# Every hidden Boolean function occurs in one compatible family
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

open Mixed (once)

variable {P : Prop} {L z : ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}
variable {e e' V₀ : ℕ → ℝ} {δ : ℝ}

variable {γ : ℝ}

theorem universal_family (hα : 0 < α) (hl : α < 1) (hγ : 0 < γ) (hd : 2*γ < α)
    (hm : EditTolerance b M) (hb : 0<b) (hs : b < (2:ℝ)^(1-2*γ)) :
    ∃ L, ∀ᶠ n in atTop, ∃ J : Template n (width γ n), Universal (width α n) L J ∧
      ∀ u v, M n (J.write u) (J.write v) := by
  obtain ⟨L,_,hL⟩ := wide hα
  obtain ⟨β,hβ,hβ',hv⟩ := between_rates (by linarith only [hd,hl] : 0<1-2*γ) hs
  refine ⟨L,?_⟩
  filter_upwards [hL,width_lower hγ 1,linear_margin (sub_pos.mpr hl) 1,
    linear_margin (sub_pos.mpr hβ') (L+1),hm.sparse hb hβ hv] with n hn hj hu hx hv'
  have hu' : width α n+1 ≤ n := by
    have h' : (width α n:ℝ)+1 ≤ n := by linarith only [hu,width_upper hα n]
    exact_mod_cast h'
  have hx' : width β n + (2*width γ n+L+1) ≤ n := by
    have h' : (width β n:ℝ)+(2*width γ n+L+1) ≤ n := by
      linarith only [hx,width_upper hβ n,width_upper hγ n]
    exact_mod_cast h'
  have hm' : 2*width γ n ≤ width α n := by
    apply Nat.le_floor
    push_cast
    linarith only [width_upper hγ n,
      mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α:=ℝ) n)]
  let _ : NeZero (width γ n) := ⟨by omega⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [mul_comm] at hn
    obtain ⟨J,hJ⟩ := universal (l:=L) (n:=n) hm' (by omega) (by omega)
    refine ⟨J,hJ,fun u v => hv' _ _ ?_⟩
    apply (Nat.mul_le_mul_left _ (hJ.edits u v)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hx'

theorem Universal.marked {J : Template n j} (hJ : Universal m t J)
    (x y : BooleanFunction j) : complete_markings h s u 3 n (J.write x) (J.write y) := by
  rw [complete_markings_eq]
  exact (hJ.short x y).reads (by norm_num)
    (mt (window_status (by decide : 0<1) n 3 1 True).mp (by decide))

theorem universal_third (hα : 0<α) (hl : α<1) (hγ : 0<γ) (hd : 2*γ<α)
    (hv : 0<v) (hb : 0<b) (hs : v*b < (2:ℝ)^(1-2*γ)) :
    let M := pair (complete_markings h s u 3) (comparisons v b)
    ∃ L, ∀ᶠ n in atTop, ∃ J : Template n (width γ n), Universal (width α n) L J ∧
      ∀ x y, M n (J.write x) (J.write y) := by
  obtain ⟨L,hL⟩ := universal_family hα hl hγ hd (comparison_tolerance hb hv) (by positivity) hs
  refine ⟨L,?_⟩
  filter_upwards [hL] with n hn
  obtain ⟨J,hJ,hh⟩ := hn
  exact ⟨J,hJ,fun x y => ⟨hJ.marked h s u x y,hh _ _⟩⟩

theorem Universal.variable {J : Template n j} (hJ : Universal m t J)
    {E : Gauge} (he : ∀ d, ∀ c ∈ W n d, 0≤E n d c)
    (hd : ∀ t ≥ 1, ∀ c, c+1 ∈ W n (2*t) → 2*t ≤ k)
    (hp : 2*k*2^(2*j+t+1) ≤ allowance W E 1 n)
    (hv : 0≤v) (hε : v*(2:ℝ)^(2*j+t+1) ≤ ε*2^n)
    (x y : BooleanFunction j) :
    ReadsAt W E n (J.write x) (J.write y) ∧ Tested v ε (J.write x) (J.write y) := by
  refine ⟨(hJ.short x y).near hd he ((Nat.mul_le_mul_left _ (hJ.edits ..)).trans hp),
    tested_of_edits ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hJ.edits x y) hv).trans hε

end Coherent.Quotients.Fusion

end QGCT.Masking
