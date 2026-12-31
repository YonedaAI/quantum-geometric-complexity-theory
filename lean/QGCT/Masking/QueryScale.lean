module

public import QGCT.Masking.QueryClose
public import QGCT.Masking.LayerCriterion

/-!
# The precision forced by polynomial preservation in coherent experiments

A uniform promise over all experiments translates the sparse search
bound into an asymptotically sharp necessary precision scale. Conversely
the parity experiments alone force the bounded-degree repair guarantee.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise QGCT.Moments Filter

namespace Coherent

variable {R T : ℕ → ℕ} {e : ℕ → ℝ}

/-- Probability discrepancies small enough that their products with
the size of the truth table are bounded by a polynomial in n. -/
def Precise (e : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop, e n * 2^n ≤ p n

theorem precise (h : Layers.Weak R (fun n f g => Close f g (T n) (e n)))
    (ht : PolynomiallyBounded T) (he : ∀ᶠ n in atTop, 0 ≤ e n) : Precise e := by
  let δ : ℕ → ℝ := fun n => min (e n) (1/8)
  have ha : Admissible δ := he.mono fun n hn =>
    ⟨le_min hn (by norm_num),min_le_right _ _⟩
  obtain ⟨F,hf,hp⟩ := ball_test emptyTable (fun n => T n ^ 2) ha
  have hs : SparseScale (fun n => T n ^ 2) δ := by
    apply hp
    apply h F emptyTable
    · filter_upwards [hf,ha] with n hn hu
      exact ⟨Low.empty _,(sparse_close hu.1 hn.1).mono (min_le_left _ _)⟩
    exact Layers.Bounded.size (R := fun _ => 0) ⟨0,Eventually.of_forall fun _ => le_rfl⟩
      (Eventually.of_forall fun _ => Low.empty _)
  obtain ⟨p,hu,hh⟩ := (sparseScale_iff ha).mp hs
  have hl : Precision (fun n => T n ^ 2) δ := ⟨p,hu,hh.mono fun _ hn => hn.2⟩
  refine ⟨fun n => T n ^ 2 * p n,by fun_prop,?_⟩
  filter_upwards [hh,hl.small (by fun_prop)] with n hn hm
  have ha : δ n = e n := min_eq_left (le_of_not_gt fun h' =>
    hm.not_ge (le_min h'.le le_rfl))
  rw [← ha,Nat.cast_mul]
  exact hn.2

theorem Precise.repairs (hp : Precise e) (hr : ∀ᶠ n in atTop, 0 < R n)
    (ht : PolynomiallyBounded T) (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (ho : ∀ᶠ n in atTop, 2^(R n) ≤ 2*T n) :
    Layers.Recovery R (fun n f g => Close f g (T n) (e n)) := by
  have ha : Precision T (fun n => 2*e n) := by
    obtain ⟨p,hu,hh⟩ := hp
    refine ⟨fun n => 2*p n,by fun_prop,?_⟩
    filter_upwards [hh,ho] with n hn hs
    have hv : 0 < 2^(R n) := by positivity
    have hu : (1:ℝ) ≤ T n := by exact_mod_cast (by omega : 1 ≤ T n)
    rw [mul_assoc,Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hn (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) hu)
  have hm := Measures.entries (fun n => 2*T n) (he.mono fun n h => by
    exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h : 0 ≤ 2*e n))
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hm
  obtain ⟨q,hq,hu⟩ := Layers.recovery hr hm ht ho ha
  exact ⟨q,hq,hu.mono fun _ hn => fun _ _ hg hfg => hn _ _ hg hfg.entries⟩

theorem order (h : Layers.Weak R (fun n f g => Close f g (T n) (e n)))
    (hb : Layers.Bounded R) (hr : ∀ᶠ n in atTop, 0 < R n)
    (he : ∀ᶠ n in atTop, 0 ≤ e n) : ∀ᶠ n in atTop, 2^(R n) ≤ 2*T n := by
  have hw : Layers.Weak R (fun n f g => EntryClose f g (2*T n) 0) := by
    intro F G hfg hg
    apply h F G _ hg
    filter_upwards [he,hfg] with _ hn hm
    exact ⟨hm.1,(same_of_entries hm.2).close hn⟩
  have hm := Measures.entries (e := fun _ => 0) (fun n => 2*T n)
    (Eventually.of_forall fun _ => le_rfl)
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hm
  obtain ⟨s,hs⟩ := hb
  have hh : ∀ᶠ n in atTop, ∀ r ∈ Set.Iio s, R n = r+1 → 2^r ≤ T n :=
    (eventually_all_finite (Set.finite_Iio s)).mpr fun r _ => hw.order_at hm r
  filter_upwards [hh,hs,hr] with n hn h₁ h₂
  obtain ⟨r,hr'⟩ := Nat.exists_eq_succ_of_ne_zero h₂.ne'
  have hl := hn r (by change r < s;omega) hr'
  rw [hr',pow_succ]
  omega

end Coherent

end QGCT.Masking
