module

public import QGCT.Masking.QueryTransfer
public import QGCT.Masking.QueryScale
public import QGCT.Masking.EvenTransfer

/-!
# Sharp coherent-query noise and order threshold on arbitrary tables

For polynomial query budgets T, equivalent polynomial circuit size
and equivalent polynomial maximum submodular price are both forced
exactly when T dominates n/log n and ε·2ⁿ is polynomially bounded.
The positive implication holds for unbounded query budgets as well.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics

namespace Coherent

variable {T : ℕ → ℕ} {e : ℕ → ℝ}

def Preserves (T : ℕ → ℕ) (e : ℕ → ℝ) (cost : {n : ℕ} → BooleanFunction n → ℕ) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Close (F n) (G n) (T n) (e n)) →
    (PolynomiallyBounded (fun n => cost (F n)) ↔ PolynomiallyBounded (fun n => cost (G n)))

def Weak (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Close (F n) (G n) (T n) (e n)) →
    PolynomiallyBounded (fun n => size (G n)) → PolynomiallyBounded (fun n => batchSize (F n))

def Adequate (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (T n : ℝ)) ∧ Precise e

theorem Adequate.margin (h : Adequate T e) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ᶠ n in atTop, 0 < B n ∧ Resolves n (B n) (T n) ∧ 2*e n*2^n ≤ (B n:ℝ)^2 := by
  obtain ⟨d,hd⟩ := ((scale_iff_bigO T).mpr h.1).resolves_even
  obtain ⟨p,hp,hh⟩ := h.2
  let B := fun n => n^d + 2*p n + 1
  refine ⟨B,by unfold B; fun_prop,?_⟩
  filter_upwards [hd,hh] with n hn he
  have hb : 0 < B n := Nat.succ_pos _
  refine ⟨hb,hn.trans (Nat.pow_le_pow_left (show n^d ≤ B n by unfold B; omega) _),?_⟩
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
  exact_mod_cast ((show 2*p n ≤ B n by unfold B; omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))

theorem Adequate.transfer (h : Adequate T e) :
    Preserves T e size ∧ Preserves T e batchSize := by
  obtain ⟨B,hB,hm⟩ := h.margin
  have hh (cost : {n : ℕ} → BooleanFunction n → ℕ)
      (hc : ∀ n (f g : BooleanFunction n), Close f g (T n) (e n) → 0 < B n →
        Resolves n (B n) (T n) → 2*e n*2^n ≤ (B n:ℝ)^2 →
        cost f ≤ reconstruction n (B n) (cost g+6*(n+1)))
      (F G : Tables) (hf : ∀ᶠ n in atTop, Close (F n) (G n) (T n) (e n))
      (hg : PolynomiallyBounded (fun n => cost (G n))) :
      PolynomiallyBounded (fun n => cost (F n)) := by
    have hp : PolynomiallyBounded (fun n => cost (G n)+6*(n+1)) := by fun_prop
    apply (reconstruction_poly hp hB).mono
    filter_upwards [hm,hf] with n hn hu
    exact hc n _ _ hu hn.1 hn.2.1 hn.2.2
  have hs := hh size (fun _ _ _ h hb hr he => (h.transfer hb hr he).1)
  have hp := hh batchSize (fun _ _ _ h hb hr he => (h.transfer hb hr he).2)
  exact ⟨fun F G h => ⟨hs G F (h.mono fun _ hn => hn.symm),hs F G h⟩,
    fun F G h => ⟨hp G F (h.mono fun _ hn => hn.symm),hp F G h⟩⟩

theorem Weak.order (h : Weak T e) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (T n : ℝ)) := by
  obtain ⟨F,G,ha,hg,_,hf⟩ := exists_scale_test (fun n => 2*T n)
  have hb := h F G (he.mono fun n hn => (same_of_agreement (ha n).agreement).close hn)
    (easyBudget_poly.mono_of_le hg)
  exact ((scale_iff_bigO _).mp (hf.mp hb)).trans (double_order_bigO T)

theorem Weak.adequate (h : Weak T e) (ht : PolynomiallyBounded T)
    (he : ∀ᶠ n in atTop, 0 ≤ e n) : Adequate T e :=
  ⟨h.order he,precise (R := fun _ => 0) (fun F G hf => h F G (hf.mono fun _ hn => hn.2)) ht he⟩

theorem threshold (ht : PolynomiallyBounded T) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    (Preserves T e size ↔ Adequate T e) ∧ (Preserves T e batchSize ↔ Adequate T e) ∧
    (Weak T e ↔ Adequate T e) := by
  have hs (h : Preserves T e size) : Weak T e :=
    fun F G hh hg => batch_poly_of_size ((h F G hh).mpr hg)
  have hp (h : Preserves T e batchSize) : Weak T e :=
    fun F G hh hg => (h F G hh).mpr (batch_poly_of_size hg)
  exact ⟨⟨fun h => (hs h).adequate ht he,fun h => h.transfer.1⟩,
    ⟨fun h => (hp h).adequate ht he,fun h => h.transfer.2⟩,
    ⟨fun h => h.adequate ht he,fun h => hs h.transfer.1⟩⟩

end Coherent

end QGCT.Masking
