module

public import QGCT.Masking.QueryCycleRepeated

/-!
# Robust separation and resource transfer from powered moment tests

All tolerances here are in unnormalized units. The target row may
use fewer shifts than the moments use factors. This allows the
multiplicity of a row to increase the tolerated measurement error.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter
open scoped Classical

namespace Coherent.Cycles

variable {n c r m k B l : ℕ} {f g : BooleanFunction n} {δ : ℝ}

def Close (f g : BooleanFunction n) (c d : ℕ) (δ : ℝ) :=
  ∀ xs : Fin d → BitString n, |moment f xs ^ c - moment g xs ^ c| ≤ δ

theorem Close.symm (h : Close f g c m δ) : Close g f c m δ :=
  fun xs => (abs_sub_comm ..).trans_le (h xs)

def Signal (n r c k : ℕ) (δ : ℝ) :=
  ∀ (f : BooleanFunction n) (a : Fin r → BitString n) {m : ℕ} (z : Fin m → BitString n),
    (δ+1/2) * (m:ℝ)^(2*k) ≤ energy c k (row f r a) z f

theorem signal_pairs (h : δ+1/2 ≤ ((2:ℝ)^n)^l) : Signal n r (r+2*l) k δ := by
  intro f a m z
  exact (mul_le_mul h (energy_self a f z) (by positivity) (by positivity)).trans
    (energy_many ..)

theorem Close.blocks {F : Finset (BooleanFunction n)} (h : Close f g c (2*k) δ)
    (hs : Signal n r c k δ) (hg : g ∈ F) : ¬ WinsFor F f r c k 2 m := by
  rintro ⟨a,z,hz⟩
  have he := (le_abs_self _).trans (energy_stable h (row f r a) z)
  have hl := hs f a z
  have hu := hz g hg
  norm_num at hu
  linarith only [he,hl,hu]

theorem Close.bounds (h : Close f g c (2*k) δ) (hr : 0 < r) (hs : Signal n r c k δ)
    (hk : 0 < k) (hB : 0 < B) (ha : 2 * 2^(n*c) ≤ B^(2*k)) :
    size f ≤ paid n c B (size g) ∧ batchSize f ≤ paid n c B (batchSize g) := by
  constructor
  · exact le_of_not_gt fun hh => h.blocks hs ((Table.in_circuits g).mpr le_rfl)
      (gate_for hB hr hk (by decide) ha hh)
  exact le_of_not_gt fun hh => h.blocks hs ((Table.in_prices g).mpr (Nat.le_ceil _))
    (price_for hB hr hk (by decide) ha hh)

theorem room (h : Resolves n B k) (hc : 0 < c) : 2 * 2^(n*c) ≤ (B^c)^(2*k) := by
  rw [← pow_mul B,mul_comm c (2*k),pow_mul B]
  apply le_trans _ (Nat.pow_le_pow_left h c)
  rw [← pow_mul,add_mul,one_mul,add_comm,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow hc.ne' _)

variable {x y : Tables} {R K C A : ℕ → ℕ} {e : ℕ → ℝ}

theorem robust (hC : PolynomiallyBounded C) (hA : PolynomiallyBounded A)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) (C n) (2*K n) (e n) ∧
      0 < R n ∧ Signal n (R n) (C n) (K n) (e n) ∧ 0 < K n ∧
      0 < A n ∧ 2 * 2^(n*C n) ≤ A n^(2*K n)) :
    (PolynomiallyBounded (fun n => size (x n)) ↔ PolynomiallyBounded (fun n => size (y n))) ∧
    (PolynomiallyBounded (fun n => batchSize (x n)) ↔ PolynomiallyBounded (fun n => batchSize (y n))) := by
  refine ⟨⟨fun hx => (paid_poly hC hA hx).mono ?_,fun hy => (paid_poly hC hA hy).mono ?_⟩,
    ⟨fun hx => (paid_poly hC hA hx).mono ?_,fun hy => (paid_poly hC hA hy).mono ?_⟩⟩
  all_goals filter_upwards [h] with n hn; obtain ⟨he,hr,hs,hk,hb,ha⟩ := hn
  · exact (he.symm.bounds hr hs hk hb ha).1
  · exact (he.bounds hr hs hk hb ha).1
  · exact (he.symm.bounds hr hs hk hb ha).2
  exact (he.bounds hr hs hk hb ha).2

theorem transfer (hc : 0 < c) (hr : 0 < r) (hK : Scale K)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) c (2*K n) (e n) ∧ Signal n r c (K n) (e n)) :
    (PolynomiallyBounded (fun n => size (x n)) ↔ PolynomiallyBounded (fun n => size (y n))) ∧
    (PolynomiallyBounded (fun n => batchSize (x n)) ↔ PolynomiallyBounded (fun n => batchSize (y n))) := by
  obtain ⟨d,hd⟩ := hK.resolves_even
  apply robust (C := fun _ => c) (R := fun _ => r) (K := K) (A := fun n => (n^d)^c)
    (e := e) (by fun_prop) (by fun_prop)
  filter_upwards [h,hd,eventually_ge_atTop 1] with n hh hn hpos
  exact ⟨hh.1,hr,hh.2,hn.pos,pow_pos (pow_pos hpos d) _,room hn hc⟩

end Coherent.Cycles

end QGCT.Masking
