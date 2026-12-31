module

public import QGCT.Masking.Translation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Integral counts on the fibers of a family of signs

Products over independent signs have zero sum except for the empty
product. If a Boolean sign has nonzero correlation only with singleton
products, counting each fiber bounds the total absolute correlation.
Counting again with one prescribed sign flipped forces each individual
correlation to be a multiple of the number of fibers.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

variable {D I : Type*} [Fintype D]

def block (Y : I → D → ℤ) (T : Finset I) (x : D) := ∏ i ∈ T, Y i x

def weight (Y : I → D → ℤ) (S : Finset I) (u : I → ℤ) (x : D) :=
  ∏ i ∈ S, (1 + u i * Y i x)

def corr (Y : I → D → ℤ) (H : D → ℤ) (i : I) := ∑ x, H x * Y i x

theorem expand_weight (Y : I → D → ℤ) (S : Finset I) (u : I → ℤ) (H : D → ℤ) :
    ∑ x, H x * weight Y S u x =
      ∑ T ∈ S.powerset, (∏ i ∈ T, u i) * ∑ x, H x * block Y T x := by
  simp only [weight,prod_one_add,prod_mul_distrib,mul_sum,block]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro x _
  ring

theorem weight_sum (Y : I → D → ℤ) (S : Finset I) (u : I → ℤ)
    (hzero : ∀ T ⊆ S, T.Nonempty → ∑ x, block Y T x = 0) :
    ∑ x, weight Y S u x = (Fintype.card D : ℤ) := by
  have he := expand_weight Y S u (fun _ => 1)
  simp only [one_mul] at he
  rw [he,sum_eq_single (∅ : Finset I)]
  · simp [block]
  · intro T hT hn
    rw [hzero T (mem_powerset.mp hT) (ne_empty_iff_nonempty.mp hn),mul_zero]
  · simp

theorem weighted_sum (Y : I → D → ℤ) (S : Finset I) (u : I → ℤ) (H : D → ℤ)
    (hhigh : ∀ T ⊆ S, T.card ≠ 1 → ∑ x, H x * block Y T x = 0) :
    ∑ x, H x * weight Y S u x = ∑ i ∈ S, u i * corr Y H i := by
  rw [expand_weight]
  let F (T : Finset I) := (∏ i ∈ T, u i) * ∑ x, H x * block Y T x
  have he : ∑ T ∈ S.powersetCard 1, F T = ∑ T ∈ S.powerset, F T := by
    apply sum_subset
    · exact fun T hT => mem_powerset.mpr (mem_powersetCard.mp hT).1
    intro T ht hn
    have hT := mem_powerset.mp ht
    have hne : T.card ≠ 1 := fun h => hn (mem_powersetCard.mpr ⟨hT,h⟩)
    simp [F,hhigh T hT hne]
  rw [← he,powersetCard_one,sum_map]
  simp [F,block,corr]

omit [Fintype D] in
theorem weight_value (Y : I → D → ℤ) (S : Finset I) (u : I → ℤ)
    (hy : ∀ i x, Y i x ^ 2 = 1) (hu : ∀ i, u i ^ 2 = 1) (x : D) :
    weight Y S u x = 0 ∨ weight Y S u x = 2 ^ S.card := by
  by_cases ht : ∀ i ∈ S, u i * Y i x = 1
  · right
    unfold weight
    rw [← prod_const (s := S)]
    apply prod_congr rfl
    intro i hi
    rw [ht i hi]
    norm_num
  push Not at ht
  obtain ⟨i,hi,hn⟩ := ht
  have hs : (u i * Y i x) ^ 2 = 1 := by rw [mul_pow,hu,hy,one_mul]
  left
  apply prod_eq_zero hi
  rw [(sq_eq_one_iff.mp hs).resolve_left hn]
  norm_num

/-- Counting the negative outputs in each prescribed fiber gives
nonnegativity and the exact divisibility needed after a sign flip. -/
theorem weighted_count (Y : I → D → ℤ) (S : Finset I) (u : I → ℤ) (H : D → ℤ)
    (hy : ∀ i x, Y i x ^ 2 = 1) (hu : ∀ i, u i ^ 2 = 1) (hh : ∀ x, H x ^ 2 = 1)
    (hzero : ∀ T ⊆ S, T.Nonempty → ∑ x, block Y T x = 0)
    (hhigh : ∀ T ⊆ S, T.card ≠ 1 → ∑ x, H x * block Y T x = 0) :
    ∃ q : ℤ, 0 ≤ q ∧ (Fintype.card D : ℤ) - ∑ i ∈ S, u i * corr Y H i =
      2 * 2 ^ S.card * q := by
  let q (x : D) := if H x = -1 ∧ weight Y S u x = 2^S.card then (1 : ℤ) else 0
  refine ⟨∑ x, q x, sum_nonneg fun x _ => by unfold q; split <;> decide, ?_⟩
  rw [← weight_sum Y S u hzero, ← weighted_sum Y S u H hhigh, ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  rcases weight_value Y S u hy hu x with he|he <;>
    rcases sq_eq_one_iff.mp (hh x) with hx|hx <;>
    simp [q,he,hx,show (0 : ℤ) ≠ 2^S.card from (by positivity : (0 : ℤ) < 2^S.card).ne]
  ring

/-- The exact denominator and the absolute correlation bound,
including coordinates with zero correlation. -/
theorem fiber_parameters (Y : I → D → ℤ) (S : Finset I) (H : D → ℤ)
    (hy : ∀ i x, Y i x ^ 2 = 1) (hh : ∀ x, H x ^ 2 = 1)
    (hzero : ∀ T ⊆ S, T.Nonempty → ∑ x, block Y T x = 0)
    (hhigh : ∀ T ⊆ S, T.card ≠ 1 → ∑ x, H x * block Y T x = 0)
    : (∀ i ∈ S, (2 : ℤ)^S.card ∣ corr Y H i) ∧
      (∑ i ∈ S, |corr Y H i|) ≤ (Fintype.card D : ℤ) := by
  classical
  constructor
  · intro i hi
    let u (_ : I) : ℤ := 1
    have hu (j : I) : u j ^ 2 = 1 := by simp [u]
    obtain ⟨q,_,he⟩ := weighted_count Y S u H hy hu hh hzero hhigh
    let v (j : I) := if j = i then -u j else u j
    have hv (j : I) : v j ^ 2 = 1 := by unfold v; split <;> simp [hu]
    obtain ⟨r,_,hr⟩ := weighted_count Y S v H hy hv hh hzero hhigh
    have heq : ∑ j ∈ S.erase i, v j * corr Y H j =
        ∑ j ∈ S.erase i, u j * corr Y H j := by
      apply sum_congr rfl
      intro j hj
      simp [v,(mem_erase.mp hj).1]
    rw [← add_sum_erase _ _ hi, heq, show v i = -u i by simp [v]] at hr
    rw [← add_sum_erase _ _ hi] at he
    refine ⟨r-q,?_⟩
    rw [show u i = 1 from rfl] at he hr
    linarith only [he,hr]
  let u (i : I) : ℤ := if corr Y H i < 0 then -1 else 1
  have hu (i : I) : u i ^ 2 = 1 := by unfold u; split <;> decide
  obtain ⟨q,hq,he⟩ := weighted_count Y S u H hy hu hh hzero hhigh
  have hp : 0 ≤ 2 * (2 : ℤ)^S.card * q := by positivity
  have ha (i : I) : |corr Y H i| = u i * corr Y H i := by
    unfold u
    split
    · rw [abs_of_neg (by assumption),neg_one_mul]
    rw [abs_of_nonneg (by omega),one_mul]
  simp_rw [ha]
  linarith only [he,hp]

/-- The arithmetic constraint on an isolated independent block in the
Fourier support of a Boolean sign. -/
theorem concentration (Y : I → D → ℤ) (S : Finset I) (H : D → ℤ)
    (hy : ∀ i x, Y i x ^ 2 = 1) (hh : ∀ x, H x ^ 2 = 1)
    (hzero : ∀ T ⊆ S, T.Nonempty → ∑ x, block Y T x = 0)
    (hhigh : ∀ T ⊆ S, T.card ≠ 1 → ∑ x, H x * block Y T x = 0)
    (hactive : ∀ i ∈ S, corr Y H i ≠ 0) :
    S.card * 2 ^ S.card ≤ Fintype.card D := by
  obtain ⟨hd,hb⟩ := fiber_parameters Y S H hy hh hzero hhigh
  have hs := sum_le_sum (s := S) (fun i hi =>
    Int.le_of_dvd (abs_pos.mpr (hactive i hi)) ((dvd_abs _ _).mpr (hd i hi)))
  rw [sum_const,nsmul_eq_mul] at hs
  exact_mod_cast hs.trans hb

end Rigidity

end QGCT.Masking
