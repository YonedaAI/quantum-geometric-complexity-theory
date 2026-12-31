module

public import QGCT.Masking.QueryProfileRoots

/-!
# Exponential robust ambiguity at bounded usable order

The lower bound holds on every sufficiently large width where the
usable half-order stays below a fixed constant. The same polynomial
reference budget and exponent work across those widths.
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

def fraction (p n : ℕ) := 2^(n/p)

theorem fraction_base (hp : 0 < p) : Base (fraction p) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (power_domination 2)
  filter_upwards [eventually_ge_atTop (p*(k+2*p))] with n hn
  have hu : k+2*p ≤ n/p := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
  have hh := Nat.lt_mul_div_succ n hp
  apply le_trans _ (hk (n/p) (by omega)).le
  nlinarith

theorem fraction_dominates (hp : 0 < p) (h : PolynomiallyBounded F) :
    ∀ᶠ n in atTop, F n ≤ fraction p n := by
  obtain ⟨d,hd⟩ := h
  have hh : PolynomiallyBounded (fun n => (p*(n+1))^d) := by fun_prop
  obtain ⟨e,he⟩ := hh
  obtain ⟨k,hk⟩ := eventually_atTop.mp (he.and (power_domination e))
  filter_upwards [hd,eventually_ge_atTop (k*p)] with n hn hu
  have hh := hk (n/p) ((Nat.le_div_iff_mul_le hp).mpr hu)
  exact hn.trans ((Nat.pow_le_pow_left (Nat.lt_mul_div_succ n hp).le d).trans
    (hh.1.trans hh.2.le))

theorem radius_exponent (c : ℕ) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ n in atTop, ∀ l : ℕ, 2^n ≤ (l+2)^c →
      radiusCost n (fraction p n) + fraction p n < l := by
  have hp : PolynomiallyBounded (fun x => (radiusCost x x + x + 2)^c) := by
    dsimp only [radiusCost,overhead]
    fun_prop
  obtain ⟨e,he⟩ := hp
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  refine ⟨e+1,by omega,?_⟩
  filter_upwards [fraction_base (Nat.succ_pos e),eventually_ge_atTop k,
    eventually_ge_atTop 1] with n hn hu hl
  intro l h
  let x := fraction (e+1) n
  have hx := hk x (hu.trans hn)
  have hr : radiusCost n x ≤ radiusCost x x := by
    have hw : n ≤ x := hn
    dsimp only [radiusCost,overhead]
    gcongr
  have ht : x^e < 2^n := by
    unfold x fraction
    rw [← pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1<2)]
    have hm := Nat.div_mul_le_self n (e+1)
    rw [Nat.mul_succ] at hm
    rcases Nat.eq_zero_or_pos (n/(e+1)) with hh|hh
    · simp only [hh,zero_mul]
      exact hl
    omega
  by_contra! hv
  have hh : l+2 ≤ radiusCost x x + x + 2 := by change l ≤ radiusCost n x + x at hv; omega
  exact ht.not_ge (h.trans ((Nat.pow_le_pow_left hh c).trans hx))

theorem shallow (h : Magnitude.depth U n ≤ j) (hc : load U n ≤ (l+2)^c) :
    2^n ≤ (l+2)^((c+1)*(j+1)) := by
  have hh : 2^(n/(j+1)) ≤ (l+2)^c :=
    (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.div_le_div_left (Nat.add_le_add_right h 1) (by omega))).trans hc
  rw [pow_mul,pow_succ]
  apply (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ n)).trans
  exact (ceiling_exp hh le_rfl).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem Lower.shallow_gaps (h : Lower α U M) (ha : 0 < α) (hl : α ≤ 1) (r j : ℕ) :
    ∃ B, PolynomiallyBounded B ∧ ∃ p : ℕ, 0 < p ∧ ∀ᶠ n in atTop,
      Magnitude.depth U n ≤ j →
      Gap M n (width α n) r (B n) (fraction p n) (fraction p n) := by
  obtain ⟨D,hd,c,hc⟩ := h.packing ha hl
  obtain ⟨B,hB,hb⟩ := hd.gaps r
  obtain ⟨p,hp,ht⟩ := radius_exponent ((c+1)*(j+1))
  refine ⟨B,hB,p,hp,?_⟩
  filter_upwards [hb,hc,ht] with n hn hu hh
  intro he
  have hw := hh (D n) (shallow he hu)
  exact (hn (fraction p n) (by omega)).mono (by omega)

end Coherent.Quotients.Fusion

end QGCT.Masking
