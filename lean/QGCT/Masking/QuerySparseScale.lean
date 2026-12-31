module

public import QGCT.Masking.QuerySparseCertificate

/-!
# Asymptotic preservation with a variable amplification budget

The scale hypothesis is imposed after splitting the query count among
r parallel tests and paying for the number of XOR factors. The tests
can use any chosen positive number of slices up to the table size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Sparsify

variable {L T K R S Q : ℕ → ℕ} {e : ℕ → ℝ} {d r c l : ℕ}
    {f g : Tables} {a b w : ℝ} {M : Magnitude.Tests}

theorem divide (ht : Scale T) (hr : 0 < r) : Scale (fun n => T n/r) := by
  have hp : PolynomiallyBounded (fun n => 2^(n/(T n+1))) := ht
  apply (show PolynomiallyBounded (fun n => (2^(n/(T n+1)) * 2)^r) by fun_prop).mono_of_le
  intro n
  dsimp only
  rw [← pow_succ,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (T n/r))
  apply (Nat.div_mul_le_self ..).trans
  rw [mul_assoc]
  have hh : T n+1 ≤ r * (T n/r+1) := Nat.lt_mul_div_succ _ hr
  exact (Nat.lt_mul_div_succ n (Nat.succ_pos (T n))).le.trans
    ((mul_comm ..).le.trans (Nat.mul_le_mul_left _ hh))

def factorCost (l : ℕ) := l+1+(l+1)+8

theorem comparable (hl : PolynomiallyBounded L) (hk : Scale (fun n => K n / factorCost (L n)))
    (hx : ∀ᶠ n in atTop, Protected (f n) (g n) (L n) (K n))
    (hy : ∀ᶠ n in atTop, Protected (g n) (f n) (L n) (K n)) : Noise.Comparable f g := by
  obtain ⟨d,hd⟩ := hk.resolves_even
  let B (n : ℕ) := n^d
  let C n := L n + 1 + (L n + 1)
  have hh (x y : Tables) (h : ∀ᶠ n in atTop, Protected (x n) (y n) (L n) (K n)) :
      ∀ᶠ n in atTop, size (x n) ≤ Cycles.paid n (C n) (B n) (size (y n)) ∧
        batchSize (x n) ≤ Cycles.paid n (C n) (B n) (batchSize (y n)) := by
    filter_upwards [h,hd,eventually_ge_atTop 1] with n he hr hn
    have hp : 0 < B n := pow_pos hn d
    apply he.finite (hr.pos.trans_le (Nat.div_le_self ..)) hp
    apply (room hr (L n)).trans
    rw [← pow_mul,mul_left_comm]
    exact Nat.pow_le_pow_right hp (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
  have hb : PolynomiallyBounded B := by unfold B; fun_prop
  have hc : PolynomiallyBounded C := by unfold C; fun_prop
  have hs {s : ℕ → ℕ} := fun h : PolynomiallyBounded s => Cycles.paid_poly hc hb h
  have hu := hh f g hx
  have hv := hh g f hy
  exact ⟨⟨fun h => (hs h).mono (hv.mono fun _ hn => hn.1),
    fun h => (hs h).mono (hu.mono fun _ hn => hn.1)⟩,
    ⟨fun h => (hs h).mono (hv.mono fun _ hn => hn.2),
    fun h => (hs h).mono (hu.mono fun _ hn => hn.2)⟩⟩

def Capacity (L T R : ℕ → ℕ) :=
  PolynomiallyBounded L ∧ Scale (fun n => T n/R n/factorCost (L n)) ∧
    ∀ᶠ n in atTop, R n ≤ 2^n

theorem fixed_capacity (ht : Scale T) (hr : 0 < r) (l : ℕ) :
    Capacity (fun _ => l) T (fun _ => r) := by
  refine ⟨by fun_prop,divide (divide ht hr) (by unfold factorCost;omega),?_⟩
  filter_upwards [eventually_ge_atTop r] with n hn
  exact hn.trans (Nat.lt_two_pow_self.le)

theorem Capacity.close (h : Capacity L T R) (he : ∀ᶠ n in atTop, 0 ≤ e n ∧
    (8*e n)^2 < R n*((2:ℝ)^n)^(L n))
    (ha : ∀ᶠ n in atTop, Cycles.Close (f n) (g n) (L n+1) (2*T n) (e n)) :
    Noise.Comparable f g := by
  apply comparable h.1 h.2.1
  · filter_upwards [ha,h.2.2,he] with n hn hw hp
    exact protected_of_close hn (Nat.mul_div_le ..) hw hp.1 hp.2
  filter_upwards [ha,h.2.2,he] with n hn hw hp
  exact protected_of_close hn.symm (Nat.mul_div_le ..) hw hp.1 hp.2

def Checks (L T Q : ℕ → ℕ) (e : ℕ → ℝ) : Magnitude.Tests :=
  fun n x y => Agrees x y (L n+1) (T n) (Q n) (e n)

theorem Capacity.sparse (h : Capacity L T R) (he : ∀ᶠ n in atTop,
    0 < S n ∧ S n ≤ R n*(2^n)^(L n) ∧ S n ≤ 2^(Q n) ∧
      (16384 * 2^n * e n)^2 * ((2:ℝ)^n)^(L n) < S n*(R n:ℝ)) :
    Cycles.Both (Checks L T (fun n => Q n+4) e) := by
  rw [Cycles.both_iff]
  intro f g hfg
  apply comparable h.1 h.2.1
  · filter_upwards [hfg,h.2.2,he] with n hn hw hp
    exact Agrees.protected hn (Nat.mul_div_le ..) hw hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  filter_upwards [hfg,h.2.2,he] with n hn hw hp
  exact Agrees.protected (Agrees.symm hn) (Nat.mul_div_le ..) hw hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

end Coherent.Sparsify

end QGCT.Masking
