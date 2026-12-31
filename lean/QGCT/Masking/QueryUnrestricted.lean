module

public import QGCT.Masking.QueryBudgetScale
public import QGCT.Masking.NoiseUnrestricted

/-!
# The exact coherent threshold, with no restrictions on query growth

At each width the competing Boolean tables are arbitrary. The number
of queries may be zero or arbitrarily large. The tolerance may be any
eventually nonnegative function. The criterion requires eventual error
below one, order Ω(n/log n), and raw error at most the squared query
budget times a polynomial.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter

namespace Coherent

variable {T : ℕ → ℕ} {e : ℕ → ℝ}

theorem close_full {n t : ℕ} (f g : BooleanFunction n) {ε : ℝ} (he : 1 ≤ ε) :
    Close f g t ε := by
  intro Z _ x hx U A hs hA
  let E : Experiment n t :=
    { Z := Z, x := x, unit := hx, U := U, A := A, symm := hs, effect := hA }
  change |(∑ a, E.accept (translates f a)) - (∑ a, E.accept (translates g a))| ≤ _
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : BitString n, ε := by
      apply sum_le_sum
      intro a _
      obtain ⟨h₁,h₂⟩ := E.range (translates f a)
      obtain ⟨h₃,h₄⟩ := E.range (translates g a)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by rw [sum_const,card_univ,rows,nsmul_eq_mul]; push_cast; ring

theorem Weak.strict (h : Weak T e) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    ∀ᶠ n in atTop, e n < 1 := by
  have ht : Transfer 0 (fun n f g => Close f g (T n) (e n)) batchSize := by
    intro F G hf
    exact h F G (hf.mono fun _ hn => hn.2)
      (Layers.Bounded.size (R := fun _ => 0) ⟨0,Eventually.of_forall fun _ => le_rfl⟩
        (hf.mono fun _ hn => hn.1))
  have hr : ∀ᶠ n in atTop, Close (emptyTable n) (emptyTable n) (T n) (e n) :=
    he.mono fun _ hn => Same.close (fun _ _ _ _ _ _ _ _ => rfl) hn
  filter_upwards [ht.nontrivial hr] with n hn
  exact lt_of_not_ge fun he' => hn (fun f => close_full f _ he')

theorem Weak.resolution (h : Weak T e) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Resolution T e := by
  refine ⟨h.order he,h.strict he,?_⟩
  let δ : ℕ → ℝ := fun n => min (e n) (1/8)
  have ha : Admissible δ := he.mono fun _ hn =>
    ⟨le_min hn (by norm_num),min_le_right _ _⟩
  obtain ⟨F,hf,hp⟩ := ball_test emptyTable (fun n => T n ^ 2) ha
  have hs : SparseScale (fun n => T n ^ 2) δ := by
    apply hp
    apply h F emptyTable
    · filter_upwards [hf,ha] with n hn hu
      exact (sparse_close hu.1 hn.1).mono (min_le_left _ _)
    exact Layers.Bounded.size (R := fun _ => 0) ⟨0,Eventually.of_forall fun _ => le_rfl⟩
      (Eventually.of_forall fun _ => Low.empty _)
  obtain ⟨p,hu,hh⟩ := (sparseScale_iff ha).mp hs
  refine ⟨fun n => 8*p n,by fun_prop,?_⟩
  filter_upwards [hh,h.strict he,he] with n hn hl h₀
  have hm : e n ≤ 8*δ n := by
    unfold δ
    rcases le_total (e n) (1/8) with h|h
    · rw [min_eq_left h]; linarith
    rw [min_eq_right h]; linarith
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 2^n),hn.2]

theorem Resolution.transfer (h : Resolution T e) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Preserves T e size ∧ Preserves T e batchSize := by
  obtain ⟨B,hB,hm⟩ := h.margin he
  have hh (cost : {n : ℕ} → BooleanFunction n → ℕ)
      (hc : ∀ n (f g : BooleanFunction n), Margin n (T n) (B n) (e n) →
        Close f g (T n) (e n) → cost f ≤ reconstruction n (B n) (cost g+6*(n+1)))
      (F G : Tables) (hf : ∀ᶠ n in atTop, Close (F n) (G n) (T n) (e n))
      (hg : PolynomiallyBounded (fun n => cost (G n))) :
      PolynomiallyBounded (fun n => cost (F n)) := by
    have hp : PolynomiallyBounded (fun n => cost (G n)+6*(n+1)) := by fun_prop
    apply (reconstruction_poly hp hB).mono
    filter_upwards [hm,hf] with n hn hu
    exact hc n _ _ hn hu
  have hs := hh size (fun _ _ _ h hu => h.size hu (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hp := hh batchSize
    (fun _ _ _ h hu => h.price hu (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  exact ⟨fun F G h => ⟨hs G F (h.mono fun _ hn => hn.symm),hs F G h⟩,
    fun F G h => ⟨hp G F (h.mono fun _ hn => hn.symm),hp F G h⟩⟩

theorem unrestricted (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    (Preserves T e size ↔ Resolution T e) ∧
    (Preserves T e batchSize ↔ Resolution T e) ∧
    (Weak T e ↔ Resolution T e) := by
  have hs (h : Preserves T e size) : Weak T e :=
    fun F G hh hg => batch_poly_of_size ((h F G hh).mpr hg)
  have hp (h : Preserves T e batchSize) : Weak T e :=
    fun F G hh hg => (h F G hh).mpr (batch_poly_of_size hg)
  exact ⟨⟨fun h => (hs h).resolution he,fun h => (h.transfer he).1⟩,
    ⟨fun h => (hp h).resolution he,fun h => (h.transfer he).2⟩,
    ⟨fun h => h.resolution he,fun h => hs (h.transfer he).1⟩⟩

end Coherent

end QGCT.Masking
