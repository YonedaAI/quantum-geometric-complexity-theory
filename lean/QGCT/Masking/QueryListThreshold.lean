module

public import QGCT.Masking.QueryListEdits

/-!
# The exact threshold using one polynomial list length

For every query order T, even superpolynomial T, a polynomial multiplier
and polynomial list length can force transfer iff T dominates n/log n
and ε·2ⁿ is polynomial. The positive side needs just one choice of each
parameter per input length. All signed lists at that length are tested.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Noise

namespace Coherent.Amplifier

variable {T B M : ℕ → ℕ} {e : ℕ → ℝ}

def Retains (T B M : ℕ → ℕ) (e : ℕ → ℝ)
    (cost : {n : ℕ} → BooleanFunction n → ℕ) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Checks (F n) (G n) (T n) (B n) (M n) (e n)) →
    (PolynomiallyBounded (fun n => cost (F n)) ↔ PolynomiallyBounded (fun n => cost (G n)))

def WeakList (T B M : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Checks (F n) (G n) (T n) (B n) (M n) (e n)) →
    PolynomiallyBounded (fun n => size (G n)) → PolynomiallyBounded (fun n => batchSize (F n))

theorem WeakList.necessary (h : WeakList T B M e) (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (hb : PolynomiallyBounded B) (hm : PolynomiallyBounded M) : Adequate T e := by
  obtain ⟨F,G,ha,hg,_,hf⟩ := exists_scale_test (fun n => 2*T n)
  have hc := h F G (he.mono fun n hn => checks_agreement (ha n).agreement hn)
    (easyBudget_poly.mono_of_le hg)
  refine ⟨((scale_iff_bigO _).mp (hf.mp hc)).trans (double_order_bigO T),?_⟩
  let S := fun n => B n ^ 2 * M n
  have hs : PolynomiallyBounded S := by unfold S; fun_prop
  let δ : ℕ → ℝ := fun n => min (e n) (1/8)
  have hd : Admissible δ := he.mono fun _ hn =>
    ⟨le_min hn (by norm_num),min_le_right _ _⟩
  obtain ⟨U,hu,hp⟩ := ball_test emptyTable S hd
  have hsp : SparseScale S δ := by
    apply hp
    apply h U emptyTable
    · filter_upwards [hu,hd] with n hn hk
      exact fun u z hz => (checks_edits hk.1 hn.1 u z hz).trans (min_le_left _ _)
    exact Layers.Bounded.size (R := fun _ => 0) ⟨0,Eventually.of_forall fun _ => le_rfl⟩
      (Eventually.of_forall fun _ => Low.empty _)
  obtain ⟨p,hu',hh⟩ := (sparseScale_iff hd).mp hsp
  have hl : Precision S δ := ⟨p,hu',hh.mono fun _ hn => hn.2⟩
  refine ⟨fun n => S n * p n,by fun_prop,?_⟩
  filter_upwards [hh,hl.small hs] with n hn hm
  have ha : δ n = e n := min_eq_left (le_of_not_gt fun h' =>
    hm.not_ge (le_min h'.le le_rfl))
  rw [← ha,Nat.cast_mul]
  exact hn.2

theorem sufficient (h : Adequate T e) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      PolynomiallyBounded (fun n => width n (B n)) ∧
      (∀ᶠ n in atTop, 0 < B n) ∧ Retains T B (fun n => width n (B n)) e size ∧
      Retains T B (fun n => width n (B n)) e batchSize := by
  obtain ⟨B,hB,hm⟩ := h.margin
  let M := fun n => width n (B n)
  have hh (cost : {n : ℕ} → BooleanFunction n → ℕ)
      (hc : ∀ n (f g : BooleanFunction n), Checks f g (T n) (B n) (M n) (e n) →
        0 < B n → Resolves n (B n) (T n) → 2*e n*2^n ≤ (B n:ℝ)^2 →
        cost f ≤ reconstruction n (B n) (cost g+6*(n+1)))
      (F G : Tables) (hf : ∀ᶠ n in atTop, Checks (F n) (G n) (T n) (B n) (M n) (e n))
      (hg : PolynomiallyBounded (fun n => cost (G n))) :
      PolynomiallyBounded (fun n => cost (F n)) := by
    have hp : PolynomiallyBounded (fun n => cost (G n)+6*(n+1)) := by fun_prop
    apply (reconstruction_poly hp hB).mono
    filter_upwards [hm,hf] with n hn hu
    exact hc n _ _ hu hn.1 hn.2.1 hn.2.2
  have hs := hh size (fun _ _ _ h hb hr he => (h.transfer hb hr he).1)
  have hp := hh batchSize (fun _ _ _ h hb hr he => (h.transfer hb hr he).2)
  exact ⟨B,hB,by simp only [width_eq]; fun_prop,hm.mono (fun _ hn => hn.1),
    fun F G h => ⟨hs G F (h.mono fun _ hn => hn.symm),hs F G h⟩,
    fun F G h => ⟨hp G F (h.mono fun _ hn => hn.symm),hp F G h⟩⟩

theorem list_threshold (T : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    (∃ B M : ℕ → ℕ, PolynomiallyBounded B ∧ PolynomiallyBounded M ∧
      Retains T B M e size ∧ Retains T B M e batchSize) ↔ Adequate T e := by
  constructor
  · rintro ⟨B,M,hb,hm,hs,_⟩
    have hw : WeakList T B M e := fun F G h hg => batch_poly_of_size ((hs F G h).mpr hg)
    exact hw.necessary he hb hm
  intro h
  obtain ⟨B,hb,hm,_,hs,hp⟩ := sufficient h
  exact ⟨B,_,hb,hm,hs,hp⟩

end Coherent.Amplifier

end QGCT.Masking
