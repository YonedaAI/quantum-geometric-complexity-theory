module

public import QGCT.Masking.NoiseOrder

/-!
# An eventual order lower bound for every fixed positive degree

At a width where the order falls short, choose the most expensive
partner of the balanced odd-power reference. Taking this maximum
allows the order to oscillate and rules out every polynomial budget
along the exceptional widths.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Filter

namespace Noise

variable {n m r : ℕ} {T : ℕ → ℕ} {e : ℕ → ℝ}
  {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

theorem class_lower (S : Set (BooleanFunction n)) (hc : 2^m ≤ S.ncard) :
    ∃ f ∈ S, m ≤ classExponent n (batchSize f) := by
  have hs : S.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp
    ((by positivity : 0 < 2^m).trans_le hc)
  obtain ⟨f,hf,hmax⟩ := Set.exists_max_image S (fun f => maximumPrice {f}) (Set.toFinite _) hs
  let U := {u : BooleanFunction n | maximumPrice {u} ≤ (batchSize f:ℝ)}
  have hsu : S ⊆ U := fun u hu => (hmax u hu).trans (Nat.le_ceil _)
  have hu : U.ncard ≤ 2 ^ classExponent n (batchSize f) := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact class_card n _
  exact ⟨f,hf,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hc.trans ((Set.ncard_mono hsu).trans hu))⟩

theorem balanced_witness (r n : ℕ) :
    ∃ f g : BooleanFunction n, Low (r+2) g ∧ Agreement f g (2^(r+1)-1) ∧
      (∀ d, Odd d → ∀ xs : Fin d → BitString n, moment f xs = moment g xs) ∧
      2^((n-1)/2^r) ≤ classExponent n (batchSize f) := by
  by_cases hm : 0 < (n-1)/2^r
  · have hn : 0 < n := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at hm
    have hh : 2^r*((n-1)/2^r)+1 ≤ n :=
      (Nat.add_le_add_right (Nat.mul_div_le _ _) _).trans (by omega)
    obtain ⟨g,hg,hc⟩ := many_degree_balanced hm hh
    obtain ⟨f,⟨ha,ho⟩,hf⟩ := class_lower _ hc
    exact ⟨f,g,hg,ha,ho,hf⟩
  exact ⟨emptyTable n,emptyTable n,Low.empty _,fun _ _ _ => rfl,fun _ _ _ => rfl,
    by simp [Nat.eq_zero_of_le_zero (le_of_not_gt hm),classExponent]⟩

theorem block_growth (r j : ℕ) : ∀ᶠ n in atTop, n^j < 2^((n-1)/2^r) := by
  let a := 2^r
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [power_domination (j*a+a),eventually_ge_atTop 2] with n hn hn'
  by_contra! h
  have hb : n ≤ ((n-1)/a)*a+a := by
    have hm := Nat.mod_lt (n-1) ha
    have hq := Nat.mod_add_div (n-1) a
    rw [Nat.mul_comm a] at hq
    omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  rw [pow_add,pow_mul] at hh
  apply hn.not_ge
  rw [pow_add,pow_mul]
  exact hh.trans (Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left hn' _))

def DegreePrice (r : ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Low (r+2) (G n) ∧ P n (F n) (G n)) →
    PolynomiallyBounded (fun n => batchSize (F n))

def DegreeSize (r : ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Low (r+2) (G n) ∧ P n (F n) (G n)) →
    PolynomiallyBounded (fun n => size (F n))

theorem DegreeSize.price (h : DegreeSize r P) : DegreePrice r P :=
  fun f g hf => batch_poly_of_size (h f g hf)

theorem Measures.order (hp : Measures P T e) (h : DegreePrice r P) :
    ∀ᶠ n in atTop, 2^r ≤ T n := by
  choose F G hg ha ho hc using balanced_witness r
  let U : Tables := fun n => if T n < 2^r then F n else G n
  have hh : PolynomiallyBounded (fun n => batchSize (U n)) := by
    apply h U G
    filter_upwards [hp] with n hn
    refine ⟨hg n,(hn _ _).2.2 ?_ ?_⟩
    · unfold U
      split
      · apply (ha n).mono
        rw [pow_succ]
        omega
      exact fun _ _ _ => rfl
    unfold U
    split
    · exact ho _
    exact fun _ _ _ => rfl
  obtain ⟨j,hj⟩ := classExponent_poly hh
  filter_upwards [hj,block_growth r j] with n hn hb
  by_contra! ht
  have hu : U n = F n := ite_eq_left ht
  rw [hu] at hn
  exact hb.not_ge ((hc n).trans hn)

end Noise

end QGCT.Masking
