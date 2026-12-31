module

public import QGCT.Masking.QuerySparseRows
public import QGCT.Masking.QueryFreeTransfer

/-!
# Quantitative circuit and price transfer at bounded initial support

The detector uses monomial intervening gates, arbitrary terminal
effects and at most sixteen times the chosen power of two as support.
All support parameters here count bits, as in the quadratic bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments
open Noise (combine emptyTable)
open scoped Classical

namespace Coherent.Sparsify

open Cycles (row energy observed)
open Free (probes)
open Coherent.Dense.Quadratic (Sparse)

variable {n m l c k t s q D B : ℕ} {f g u : BooleanFunction n}
    {z : Fin m → BitString n} {δ ε : ℝ}

def Agrees (f g : BooleanFunction n) (c t q : ℕ) (ε : ℝ) :=
  ∀ E : Experiment n t, Sparse E q (fun _ => 0) → Dense.distance E c g f ≤ ε

theorem Agrees.symm (h : Agrees f g c t q ε) : Agrees g f c t q ε := by
  intro E hE
  simpa only [Dense.distance,abs_sub_comm] using h E hE

def Resolves (n l D s q : ℕ) (ε δ : ℝ) :=
  0 < δ ∧ 1 ≤ D*δ^2 ∧ δ * 2^n ≤ 1/8 ∧ 0 < s ∧ s ≤ (2^n)^l ∧ s ≤ 2^q ∧
    16384 * 2^n * ε < Real.sqrt (s/((2:ℝ)^n)^l)

theorem Agrees.blocks (h : Agrees f g (l+1) t (q+4) ε) (hr : Resolves n l D s q ε δ)
    (hk : 0 < k) (ht : k ≤ t) {F : Finset (BooleanFunction n)} (hg : g ∈ F) :
    ¬ Cycles.WinsFor F f 2 (l+1+(l+1)) k D m := by
  rintro ⟨a,z,hz⟩
  obtain ⟨hd,hw,hd',hs,hr,hq,hl⟩ := hr
  have he := hz g hg
  have hu := Cycles.energy_nonneg (c := l+1+(l+1)) (k := k) (row f 2 a) z g
  have hm : NeZero m := ⟨fun h => by
    rw [show (m:ℝ) = 0 by exact_mod_cast h,zero_pow (by positivity)] at he
    exact he.not_ge (mul_nonneg (Nat.cast_nonneg _) hu)⟩
  have hE : energy (l+1+(l+1)) k (row f 2 a) z g ≤ δ^2*(m:ℝ)^(2*k) := by
    apply le_trans (le_mul_of_one_le_left hu hw)
    rw [mul_comm (D:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left he.le (sq_nonneg _)
  obtain ⟨E,hF,hh⟩ := detect f a hd hd' ht hE hs hr hq
  exact hl.not_ge (hh.trans (mul_le_mul_of_nonneg_left (h E hF) (by positivity)))

theorem Agrees.bounds (h : Agrees f g (l+1) t (q+4) ε) (hr : Resolves n l D s q ε δ)
    (hk : 0 < k) (ht : k ≤ t) (hB : 0 < B)
    (ha : D * 2^(n*(l+1+(l+1))) ≤ B^(2*k)) :
    size f ≤ Cycles.paid n (l+1+(l+1)) B (size g) ∧
      batchSize f ≤ Cycles.paid n (l+1+(l+1)) B (batchSize g) := by
  have hp : 0 < D := by
    have hu := hr.2.1
    by_contra! hh
    norm_num [Nat.eq_zero_of_le_zero hh] at hu
  constructor
  · exact le_of_not_gt fun hh => h.blocks hr hk ht ((Table.in_circuits g).mpr le_rfl)
      (Cycles.gate_for hB (by decide) hk hp ha hh)
  exact le_of_not_gt fun hh => h.blocks hr hk ht ((Table.in_prices g).mpr (Nat.le_ceil _))
    (Cycles.price_for hB (by decide) hk hp ha hh)

end Coherent.Sparsify

end QGCT.Masking
