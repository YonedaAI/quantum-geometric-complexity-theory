module

public import QGCT.Masking.QueryFreeTransfer

/-!
# Inverse table-size precision for unrestricted coherent measurements

For at least two XOR factors and four input points, error 1/N
allows positive room in the overlap estimate. A polynomial budget
suffices on the n/log n scale for any fixed number of factors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Free

variable {n c k t B : ℕ} {ε : ℝ} {f g : BooleanFunction n}

def cost (n : ℕ) := 2^(4+2*n)

theorem gap (hn : (4:ℝ) ≤ 2^n) (hc : 2 ≤ c) (he : ε ≤ 1/2^n) :
    Resolves n c (cost n) ε (1/(4*2^n)) := by
  let N := (2:ℝ)^n
  have hN : 4 ≤ N := hn
  have hp : 0 < N := by linarith
  refine ⟨by linarith,by positivity,?_,?_⟩
  · have hh : (cost n:ℝ) = (4*N)^2 := by
      rw [cost,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm 2 n,pow_mul]
      unfold N
      ring
    change 1 ≤ (cost n:ℝ)*(1/(4*N))^2
    rw [hh,← mul_pow,mul_one_div,div_self (by positivity),one_pow]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hc
  have ht : (N-2)^2 < (1-2*(1/(4*N))-2*ε)*N^2 := by
    have hu : ε*N ≤ 1 := (le_div_iff₀ hp).mp he
    field_simp
    nlinarith only [hN,mul_le_mul_of_nonneg_right hu hp.le]
  change (N-2)^(2+r) < (1-2*(1/(4*N))-2*ε)*N^(2+r)
  rw [pow_add,pow_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ N-2)
    (by linarith : N-2 ≤ N) r) (sq_nonneg _)).trans_lt (mul_lt_mul_of_pos_right ht (pow_pos hp _))

theorem budget (h : QGCT.Moments.Resolves n B k) (c : ℕ) :
    cost n * 2^(n*(c+c)) ≤ (B^(c+c+4))^(2*k) := by
  rw [cost,← pow_add,← pow_mul B,mul_comm (c+c+4),pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left h _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem Agrees.transfer (h : Agrees f g c t ε) (hn : 2 ≤ n) (hc : 2 ≤ c)
    (he : ε ≤ 1/2^n) (ht : k ≤ t) (hB : 0 < B) (hr : QGCT.Moments.Resolves n B k) :
    size f ≤ Cycles.paid n (c+c) (B^(c+c+4)) (size g) ∧
    batchSize f ≤ Cycles.paid n (c+c) (B^(c+c+4)) (batchSize g) := by
  have hp : (4:ℝ) ≤ 2^n := by
    exact (show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hn)
  exact h.bounds (gap hp hc he) hr.pos ht (by positivity) (budget hr c)

def Checks (C T : ℕ → ℕ) (e : ℕ → ℝ) : Magnitude.Tests :=
  fun n x y => Agrees x y (C n) (T n) (e n)

variable {C T K : ℕ → ℕ} {e : ℕ → ℝ}

theorem fixed (c : ℕ) (hc : 2 ≤ c) (ht : Scale T) (he : ∀ᶠ n in atTop, e n ≤ 1/2^n) :
    Cycles.Both (Checks (fun _ => c) T e) := by
  obtain ⟨d,hd⟩ := ht.resolves_even
  have hh (x y : Tables) (h : ∀ᶠ n in atTop, Agrees (x n) (y n) c (T n) (e n)) :
      ∀ᶠ n in atTop, size (x n) ≤ Cycles.paid n (c+c) ((n^d)^(c+c+4)) (size (y n)) ∧
        batchSize (x n) ≤ Cycles.paid n (c+c) ((n^d)^(c+c+4)) (batchSize (y n)) := by
    filter_upwards [h,hd,he,eventually_ge_atTop 2] with n ha hr hl hn
    exact ha.transfer hn hc hl le_rfl (pow_pos (by omega) _) hr
  have hp {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
      PolynomiallyBounded (fun n => Cycles.paid n (c+c) ((n^d)^(c+c+4)) (s n)) :=
    Cycles.paid_poly (c := fun _ => c+c) (B := fun n => (n^d)^(c+c+4)) (by fun_prop) (by fun_prop) hs
  rw [Cycles.both_iff]
  intro x y h
  have hx := hh x y h
  have hy := hh y x (h.mono fun _ hn => Agrees.symm hn)
  exact ⟨⟨fun hs => (hp hs).mono (hy.mono fun _ hn => hn.1),
    fun hs => (hp hs).mono (hx.mono fun _ hn => hn.1)⟩,
    ⟨fun hs => (hp hs).mono (hy.mono fun _ hn => hn.2),
    fun hs => (hp hs).mono (hx.mono fun _ hn => hn.2)⟩⟩

end Coherent.Free

end QGCT.Masking
