module

public import QGCT.Masking.QueryFreeOverlap

/-!
# A finite transfer theorem for unrestricted coherent experiments

The reference ensemble becomes nearly disjoint from its known XOR
image when a hard derivative has small cross energy. The target
ensemble has a universal overlap with the same image. Approximate
agreement transfers these facts, giving an explicit contradiction.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Free

open Cycles (observed row energy WinsFor paid gate_for price_for)

variable {n m c k t D B : ℕ} {δ ε : ℝ} {f g u : BooleanFunction n}
    {E : Experiment n t} {F : Finset (BooleanFunction n)}

def Agrees (f g : BooleanFunction n) (c t : ℕ) (ε : ℝ) :=
  ∀ E : Experiment n t, Dense.distance E c g f ≤ ε

theorem Agrees.symm (h : Agrees f g c t ε) : Agrees g f c t ε := by
  intro E
  simpa only [Dense.distance,abs_sub_comm] using h E

theorem Splits.bound (h : Splits E g u c δ) :
    (1-2*δ)*((2:ℝ)^n)^c ≤ observed E g c - observed (masked E u) g c := by
  have hh (a) : 1-2*δ ≤ E.accept (row g c a) - (masked E u).accept (row g c a) := by
    rw [masked_eval]
    linarith only [h.1 a,h.2 a]
  rw [observed,observed,← sum_sub_distrib,mul_comm]
  simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using sum_le_sum (s := univ) fun a _ => hh a

theorem Agrees.raw (h : Agrees f g c t ε) (E : Experiment n t) :
    |observed E g c - observed E f c| ≤ ε*((2:ℝ)^n)^c :=
  (div_le_iff₀ (by positivity)).mp (h E)

theorem Agrees.margin (h : Agrees f g c t ε) (hn : (2:ℝ) ≤ 2^n)
    {a : Fin 2 → BitString n} (he : Splits E g (row f 2 a) c δ) :
    (1-2*δ-2*ε)*((2:ℝ)^n)^c ≤ (2^n-2)^c := by
  linarith only [he.bound,(abs_le.mp (h.raw E)).2,
    (abs_le.mp (h.raw (masked E (row f 2 a)))).1,overlap hn E f a c]

def Resolves (n c D : ℕ) (ε δ : ℝ) :=
  (2:ℝ) ≤ 2^n ∧ 0 < δ ∧ 1 ≤ D*δ^2 ∧
    (2^n-2)^c < (1-2*δ-2*ε)*((2:ℝ)^n)^c

theorem Agrees.blocks (h : Agrees f g c t ε) (hr : Resolves n c D ε δ)
    (hk : 0 < k) (ht : k ≤ t) (hg : g ∈ F) : ¬ WinsFor F f 2 (c+c) k D m := by
  rintro ⟨a,z,hz⟩
  obtain ⟨hn,hd,hw,hl⟩ := hr
  have he := hz g hg
  have hu := Cycles.energy_nonneg (c := c+c) (k := k) (row f 2 a) z g
  have hm : NeZero m := ⟨fun h => by
    rw [show (m:ℝ) = 0 by exact_mod_cast h,zero_pow (by positivity)] at he
    exact he.not_ge (mul_nonneg (Nat.cast_nonneg _) hu)⟩
  have hs : energy (c+c) k (row f 2 a) z g ≤ δ^2*(m:ℝ)^(2*k) := by
    apply le_trans (le_mul_of_one_le_left hu hw)
    rw [mul_comm (D:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left he.le (sq_nonneg _)
  obtain ⟨A,hA⟩ := separate ht hd hs
  exact hl.not_ge (h.margin hn hA)

theorem Agrees.bounds (h : Agrees f g c t ε) (hr : Resolves n c D ε δ)
    (hk : 0 < k) (ht : k ≤ t) (hB : 0 < B) (ha : D * 2^(n*(c+c)) ≤ B^(2*k)) :
    size f ≤ paid n (c+c) B (size g) ∧ batchSize f ≤ paid n (c+c) B (batchSize g) := by
  have hp : 0 < D := by
    have hu := hr.2.2.1
    by_contra! hh
    norm_num [Nat.eq_zero_of_le_zero hh] at hu
  constructor
  · exact le_of_not_gt fun hh => h.blocks hr hk ht ((Table.in_circuits g).mpr le_rfl)
      (gate_for hB (by decide) hk hp ha hh)
  exact le_of_not_gt fun hh => h.blocks hr hk ht ((Table.in_prices g).mpr (Nat.le_ceil _))
    (price_for hB (by decide) hk hp ha hh)

end Coherent.Free

end QGCT.Masking
