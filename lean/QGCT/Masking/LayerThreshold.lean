module

public import QGCT.Masking.LayerBarrier

/-!
# Necessary degree, order and precision conditions

We require polynomial preservation only from a polynomial reference
of the allowed degree. The degree barrier and the fixed-degree tests
still impose all three conditions on arbitrarily oscillating sequences.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise QGCT.Moments QGCT.Voting Filter

namespace Layers

variable {R T D : ℕ → ℕ} {e : ℕ → ℝ}
    {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

/-- Universal transfer from easy references of the specified degree. -/
def Retains (R : ℕ → ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (cost : {n : ℕ} → BooleanFunction n → ℕ) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Low (R n+1) (G n) ∧ P n (F n) (G n)) →
    PolynomiallyBounded (fun n => cost (G n)) →
      PolynomiallyBounded (fun n => cost (F n))

def Threshold (R T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  Bounded R ∧ (∀ᶠ n in atTop, 2^(R n) ≤ 2*T n) ∧ Precision T e

def Absorbs (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (D : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ f g, Agreement f g (D n) → P n f g

theorem Absorbs.tv (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Absorbs (fun n f g => TVClose f g (D n) (e n)) D := by
  filter_upwards [he] with n hn
  exact fun _ _ h S hs => (Agreement.zero h _ hs).trans hn

theorem Absorbs.entries (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Absorbs (fun n f g => EntryClose f g (D n) (e n)) D := by
  filter_upwards [he] with n hn
  exact fun _ _ h d hd xs => by simpa [h d hd] using hn

theorem Absorbs.single (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Absorbs (fun n f g => SingleClose f g (D n) (e n)) D := by
  filter_upwards [he] with n hn
  exact fun _ _ h xs => by simpa [h _ le_rfl] using hn

/-- A common necessary condition whether the resource is circuit size
or maximum submodular price. -/
def Weak (R : ℕ → ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Low (R n+1) (G n) ∧ P n (F n) (G n)) →
    PolynomiallyBounded (fun n => size (G n)) →
      PolynomiallyBounded (fun n => batchSize (F n))

theorem weak_size (h : Retains R P size) : Weak R P :=
  fun F G hh hg => batch_poly_of_size (h F G hh hg)

theorem weak_price (h : Retains R P batchSize) : Weak R P :=
  fun F G hh hg => h F G hh (batch_poly_of_size hg)

theorem Weak.bound (h : Weak R P) (hd : PowerOrder D) (ha : Absorbs P D) : Bounded R := by
  obtain ⟨F,G,hfg,_,hf⟩ := hd.families R
  apply hf.mp
  apply h F G _ (ceiling_poly.mono_of_le fun n => (hfg n).small)
  filter_upwards [ha] with n hn
  exact ⟨(hfg n).right,hn _ _ (hfg n).samples.agreement⟩

theorem Weak.order_at (h : Weak R P) (hp : Measures P T e) (r : ℕ) :
    ∀ᶠ n in atTop, R n = r+1 → 2^r ≤ T n := by
  choose F G hg ha ho hc using balanced_witness r
  let U : Tables := fun n => if R n = r+1 ∧ T n < 2^r then F n else emptyTable n
  let V : Tables := fun n => if R n = r+1 ∧ T n < 2^r then G n else emptyTable n
  have hv (n) : Low (r+2) (V n) := by
    unfold V
    split
    · exact hg n
    exact Low.empty _
  have hh : PolynomiallyBounded (fun n => batchSize (U n)) := by
    apply h U V
    · filter_upwards [hp] with n hn
      unfold U V
      split
      next he =>
        rw [he.1]
        refine ⟨hg n,(hn _ _).2.2 ((ha n).mono ?_) (ho n)⟩
        rw [pow_succ]
        omega
      exact ⟨Low.empty _,(hn _ _).2.2 (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩
    exact Bounded.size (R := fun _ => r+1) ⟨_,Eventually.of_forall fun _ => le_rfl⟩
      (Eventually.of_forall hv)
  obtain ⟨j,hj⟩ := classExponent_poly hh
  filter_upwards [hj,block_growth r j] with n hn hb
  intro hr
  by_contra! ht
  have hu : U n = F n := ite_eq_left ⟨hr,ht⟩
  rw [hu] at hn
  exact hb.not_ge ((hc n).trans hn)

theorem Weak.necessary (h : Weak R P) (hr : ∀ᶠ n in atTop, 0 < R n)
    (hd : PowerOrder D) (ha : Absorbs P D) (hp : Measures P T e)
    (ht : PolynomiallyBounded T) (he : ∀ᶠ n in atTop, 0 ≤ e n) : Threshold R T e := by
  have hb := h.bound hd ha
  have hu : DegreePrice 0 P := by
    intro F G hf
    apply h F G
    · filter_upwards [hf,hr] with n hn h₁
      exact ⟨hn.1.weaken (Nat.succ_le_succ h₁),hn.2⟩
    exact Bounded.size (R := fun _ => 1) ⟨1,Eventually.of_forall fun _ => le_rfl⟩
      (hf.mono fun _ hh => hh.1)
  refine ⟨hb,?_,(hp.necessary_poly ht he hu).2⟩
  obtain ⟨s,hs⟩ := hb
  have hh : ∀ᶠ n in atTop, ∀ r ∈ Set.Iio s, R n = r+1 → 2^r ≤ T n :=
    (eventually_all_finite (Set.finite_Iio s)).mpr fun r _ => h.order_at hp r
  filter_upwards [hh,hs,hr] with n hn h₁ h₂
  obtain ⟨r,hr'⟩ := Nat.exists_eq_succ_of_ne_zero h₂.ne'
  have hl := hn r (by change r < s;omega) hr'
  rw [hr',pow_succ]
  omega

end Layers

end QGCT.Masking
