module

public import QGCT.Masking.QueryProfileChannels

/-!
# Costs polynomial in an arbitrary growing budget

The base A may grow irregularly. We only require eventual domination
of the input width. The condition used in the classification is that
some fixed power of A covers the order-dependent cost.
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

def Fits (A F : ℕ → ℕ) := ∃ d : ℕ, ∀ᶠ n in atTop, F n ≤ A n ^ d

def Base (A : ℕ → ℕ) := ∀ᶠ n in atTop, n ≤ A n

def Retains (R : Resource) (α : ℝ) (A : ℕ → ℕ) (r : ℕ) (M : Magnitude.Tests) :=
  ∀ f g : Tables, (∀ᶠ n in atTop, Tree (width α n) r (g n) ∧ M n (f n) (g n)) →
    (Fits A (fun n => R (f n)) ↔ Fits A (fun n => R (g n)))

theorem Fits.weaken (h : Fits A F) (he : ∀ᶠ n in atTop, G n ≤ F n) : Fits A G := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,(hd.and he).mono fun _ hn => hn.2.trans hn.1⟩

theorem Base.poly (ha : Base A) (h : PolynomiallyBounded F) : Fits A F := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,(ha.and hd).mono fun _ hn => hn.2.trans (Nat.pow_le_pow_left hn.1 _)⟩

theorem Base.eval (ha : Base A) (h : PolynomiallyBounded F) : Fits A (fun n => F (A n)) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨m,hm⟩ := eventually_atTop.1 hd
  refine ⟨d,?_⟩
  filter_upwards [ha,eventually_ge_atTop m] with n hn hl
  exact hm _ (hl.trans hn)

theorem Base.sum (ha : Base A) (hf : Fits A F) (hg : Fits A G) :
    Fits A (fun n => F n + G n) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨c,hc⟩ := hg
  apply (ha.eval (show PolynomiallyBounded (fun n => n^d+n^c) by fun_prop)).weaken
  exact (hd.and hc).mono fun _ hn => Nat.add_le_add hn.1 hn.2

theorem Base.apply (ha : Base A) (hf : Fits A F) (hg : PolynomiallyBounded G) :
    Fits A (fun n => G (F n)) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨u,v,hv⟩ := polynomiallyBounded_iff_le.mp hg
  apply (ha.eval (show PolynomiallyBounded (fun n => u*(n^d+1)^v) by fun_prop)).weaken
  filter_upwards [hd] with n hn
  exact (hv _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hn _) _))

theorem Fits.price {f : Tables} (hf : Fits A (fun n => size (f n))) :
    Fits A (fun n => batchSize (f n)) :=
  hf.weaken (Eventually.of_forall fun _ => Nat.ceil_le.mpr (maximum_complexity _))

theorem Transfer.cap (h : Transfer α U M) (r : ℕ) :
    ∃ B, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, ∀ x, n ≤ x → load U n ≤ x →
      ∀ f g, Tree (width α n) r g → M n f g → PairBound f g x (B x) := by
  obtain ⟨B,hB,hb⟩ := h r
  refine ⟨fun x => tableBound x 1+B x,?_,?_⟩
  · have hh := tableBound_poly 1
    fun_prop
  filter_upwards [hb] with n hn
  intro x hx he f g hg hm
  rcases Nat.eq_zero_or_pos (Magnitude.depth U n) with ht|ht
  · unfold load at he
    rw [ht] at he
    exact (small_order hx he (by decide : 0 < 1)).weaken (Nat.le_add_right ..)
  obtain ⟨t,ht,hc⟩ := Magnitude.attained ht
  have hu : 2^(n/(t+1)) ≤ x := (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.div_le_div_left (Nat.add_le_add_right ht 1) (by omega))).trans he
  exact (hn _ hc x hx hu f g hg hm).weaken (Nat.le_add_left ..)

end Coherent.Quotients.Fusion

end QGCT.Masking
