module

public import QGCT.Masking.PositionWidth
public import QGCT.Masking.Dichotomy

/-!
# Necessary growth of target-independent pools

Write a for the ceiling binary logarithm of the number of pools,
and h for n minus the ceiling binary logarithm of their maximum size.
Universal preservation of polynomial circuit size or batch price
forces h² = O((a+n) log n), also for oscillating families. If this
ratio instead tends to infinity, one pair of families defeats every
polynomial budget eventually.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Filter

namespace Positions

abbrev Pools := (n : ℕ) → Family n

def PreservesSize (F : Pools) : Prop :=
  ∀ f g : Tables, (∀ n, Matches (F n) (f n) (g n)) →
    PolynomiallyBounded (fun n => size (g n)) → PolynomiallyBounded (fun n => size (f n))

def PreservesPrice (F : Pools) : Prop :=
  ∀ f g : Tables, (∀ n, Matches (F n) (f n) (g n)) →
    PolynomiallyBounded (fun n => batchSize (g n)) →
      PolynomiallyBounded (fun n => batchSize (f n))

def NecessaryScale (F : Pools) : Prop :=
  ∃ C : ℕ, ∀ᶠ n in atTop, deficit (F n)^2 ≤
    (4 * familyBits (F n) + 6*n) * ((Nat.log 2 n+1)*C)

def SmallPools (F : Pools) : Prop :=
  ∀ C : ℕ, ∀ᶠ n in atTop, (4 * familyBits (F n) + 6*n) * ((Nat.log 2 n+1)*C) <
    deficit (F n)^2

theorem scale_test (F : Pools) :
    ∃ f g : Tables, (∀ n, Matches (F n) (f n) (g n)) ∧
      (∀ n, size (g n) ≤ budget n) ∧
      ∀ n, 2^hiddenWidth (F n) ≤ classExponent n (batchSize (f n)) := by
  choose f g ha he hp using fun n => family_gap (F n)
  refine ⟨f,g,ha,he,fun n => le_of_not_gt ?_⟩
  intro h
  exact (hp n _ h).not_ge (Nat.le_ceil _)

theorem width_poly {F : Pools} (h : PreservesSize F ∨ PreservesPrice F) :
    PolynomiallyBounded (fun n => 2^hiddenWidth (F n)) := by
  obtain ⟨f,g,ha,he,hp⟩ := scale_test F
  have hg : PolynomiallyBounded (fun n => size (g n)) := budget_poly.mono_of_le he
  have hf : PolynomiallyBounded (fun n => batchSize (f n)) := by
    rcases h with h|h
    · exact batch_poly_of_size (h _ _ ha hg)
    exact h _ _ ha (batch_poly_of_size hg)
  exact (classExponent_poly hf).mono_of_le hp

theorem necessary_scale {F : Pools} (h : PreservesSize F ∨ PreservesPrice F) :
    NecessaryScale F := by
  obtain ⟨d,hd⟩ := width_poly h
  refine ⟨d+1,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1] with n hn h1
  have he : hiddenWidth (F n) ≤ (Nat.log 2 n+1)*d := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact hn.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le d)
  have hl : 0 < 4*familyBits (F n)+6*n := by positivity
  have ht : deficit (F n)^2 < _ := Nat.lt_mul_div_succ (deficit (F n)^2) hl
  apply ht.le.trans
  apply Nat.mul_le_mul_left
  unfold hiddenWidth at he
  rw [Nat.mul_succ]
  omega

theorem exponential_family_bound {F : Pools} (h : PreservesSize F ∨ PreservesPrice F)
    {A : ℕ} (ha : ∀ᶠ n in atTop, (F n).card ≤ 2^(A*n)) :
    ∃ C : ℕ, ∀ᶠ n in atTop, deficit (F n)^2 ≤ C * n * (Nat.log 2 n+1) := by
  obtain ⟨B,hb⟩ := necessary_scale h
  refine ⟨(4*A+6)*B,?_⟩
  filter_upwards [ha,hb] with n hn hm
  have hle : familyBits (F n) ≤ A*n := (Nat.clog_le_iff_le_pow (by decide)).mpr hn
  calc
    _ ≤ _ := hm
    _ ≤ (4*(A*n)+6*n) * ((Nat.log 2 n+1)*B) := by gcongr
    _ = _ := by ring

theorem SmallPools.width_growth {F : Pools} (h : SmallPools F) (d : ℕ) :
    ∀ᶠ n in atTop, n^d < 2^hiddenWidth (F n) := by
  apply (growth_iff_log id (fun n => hiddenWidth (F n)) tendsto_id).mpr _ d
  intro e
  filter_upwards [h e,eventually_ge_atTop 1] with n hn h1
  rw [hiddenWidth]
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm];exact hn.le)

theorem position_gap_of_growth {F : Pools} (h : SmallPools F) :
    ∃ f g : Tables, (∀ n, Matches (F n) (f n) (g n)) ∧
      (∀ n, size (g n) ≤ budget n) ∧
      ∀ s : ℕ → ℕ, PolynomiallyBounded s → ∀ᶠ n in atTop,
        (s n : ℝ) < maximumPrice {f n} ∧ s n < size (f n) := by
  choose f g ha he hp using fun n => family_gap (F n)
  refine ⟨f,g,ha,he,fun s hs => ?_⟩
  obtain ⟨d,hd⟩ := classExponent_poly hs
  filter_upwards [hd,h.width_growth d] with n hn hh
  have hl := hp n (s n) (hn.trans_lt hh)
  exact ⟨hl,Nat.cast_lt (α := ℝ) |>.mp (hl.trans_le (maximum_complexity _))⟩

theorem small_of_exponential {F : Pools} {A : ℕ}
    (ha : ∀ᶠ n in atTop, (F n).card ≤ 2^(A*n))
    (hh : ∀ C : ℕ, ∀ᶠ n in atTop, C*n*(Nat.log 2 n+1) < deficit (F n)^2) :
    SmallPools F := by
  intro B
  filter_upwards [ha,hh ((4*A+6)*B)] with n hn hm
  have hle : familyBits (F n) ≤ A*n := (Nat.clog_le_iff_le_pow (by decide)).mpr hn
  calc
    _ ≤ (4*(A*n)+6*n) * ((Nat.log 2 n+1)*B) := by gcongr
    _ = (4*A+6)*B*n*(Nat.log 2 n+1) := by ring
    _ < _ := hm

end Positions

end QGCT.Masking
