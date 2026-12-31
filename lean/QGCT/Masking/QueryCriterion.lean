module

public import QGCT.Masking.QueryScale

/-!
# Sharp preservation thresholds for all coherent experiments

For a bounded positive reference degree R and any polynomial query
budget T, universal preservation holds precisely at 2 T ≥ 2^R with
2ⁿ ε polynomial. For 2 T at most a fixed power n^a with a < 1, the
same criterion also forces boundedness of a varying degree allowance.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise QGCT.Moments Filter

namespace Coherent

variable {R T : ℕ → ℕ} {e : ℕ → ℝ}

def Threshold (R T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  Layers.Bounded R ∧ (∀ᶠ n in atTop, 2^(R n) ≤ 2*T n) ∧ Precise e

theorem criterion (hr : ∀ᶠ n in atTop, 0 < R n)
    (ht : PolynomiallyBounded T) (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (hd : Layers.Bounded R ∨ Layers.PowerOrder (fun n => 2*T n)) :
    Layers.Criterion R (fun n f g => Close f g (T n) (e n)) (Threshold R T e) := by
  let P := fun n f g => Close (n := n) f g (T n) (e n)
  have lo : Layers.Weak R P → Threshold R T e := by
    intro h
    have hb : Layers.Bounded R := hd.elim id (fun hu => h.bound hu
      (he.mono fun _ hn => fun _ _ ha => (same_of_agreement ha).close hn))
    exact ⟨hb,order h hb hr he,precise h ht he⟩
  have up : Threshold R T e → Layers.Unconditional R P size :=
    fun h => (h.2.2.repairs hr ht he h.2.1).size h.1
  have up' : Threshold R T e → Layers.Unconditional R P batchSize :=
    fun h F G hfg => batch_poly_of_size (up h F G hfg)
  exact ⟨⟨fun h => lo (Layers.weak_size h),fun h F G hfg _ => up h F G hfg⟩,
    ⟨fun h => lo (Layers.weak_price h),fun h F G hfg _ => up' h F G hfg⟩,
    ⟨fun h => lo (fun F G hfg _ => batch_poly_of_size (h F G hfg)),up⟩,
    ⟨fun h => lo (fun F G hfg _ => h F G hfg),up'⟩,
    ⟨lo,fun h F G hfg _ => up' h F G hfg⟩⟩

theorem variable_criterion (hr : ∀ᶠ n in atTop, 0 < R n)
    (hd : Layers.PowerOrder (fun n => 2*T n)) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Layers.Criterion R (fun n f g => Close f g (T n) (e n)) (Threshold R T e) :=
  criterion hr (hd.poly.mono_of_le fun n => Nat.le_mul_of_pos_left (T n) (by decide : 0 < 2)) he (.inr hd)

theorem fixed_criterion {r : ℕ} (hr : 0 < r) (ht : PolynomiallyBounded T)
    (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Classification r (fun n f g => Close f g (T n) (e n))
      ((∀ᶠ n in atTop, 2^r ≤ 2*T n) ∧ Precise e) := by
  have hb : Layers.Bounded (fun _ => r) := ⟨r,Eventually.of_forall fun _ => le_rfl⟩
  have hh := criterion (R := fun _ => r) (Eventually.of_forall fun _ => hr) ht he (.inl hb)
  have hl : Threshold (fun _ => r) T e ↔ ((∀ᶠ n in atTop, 2^r ≤ 2*T n) ∧ Precise e) :=
    ⟨And.right,fun h => ⟨hb,h⟩⟩
  exact ⟨⟨fun h => hl.mp (hh.2.2.1.mp (Layers.Recovery.size h hb)),
    fun h => h.2.repairs (R := fun _ => r) (Eventually.of_forall fun _ => hr) ht he h.1⟩,
    hh.2.2.1.trans hl,hh.2.2.2.1.trans hl⟩

end Coherent

end QGCT.Masking
