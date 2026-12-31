module

public import QGCT.Masking.NoiseOverlap

/-!
# Visible TV noise and arbitrary comparison functions

For every eventual inverse-polynomial lower bound on the allowed TV
error, arbitrary pairs preserve both polynomial cost measures exactly
when ε<1 eventually and the order is at least the cube size divided
by a polynomial. No regularity is assumed for either table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Noise

variable {D : ℕ → ℕ} {e : ℕ → ℝ}

def Visible (e : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop, 1 ≤ (p n:ℝ) * e n

theorem Visible.nonneg (he : Visible e) : ∀ᶠ n in atTop, 0 ≤ e n := by
  obtain ⟨p,_,hh⟩ := he
  filter_upwards [hh] with n hn
  by_contra! h
  exact (zero_lt_one.trans_le hn).not_ge
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le)

theorem Visible.scaled (he : Visible e) (h : Precision D e) : Precision D (fun _ => 1) := by
  obtain ⟨p,hp,hh⟩ := he
  obtain ⟨q,hq,hq'⟩ := h
  refine ⟨fun n => p n * q n,by fun_prop,?_⟩
  filter_upwards [hh,hq'] with n hn hl
  push_cast
  calc
    _ ≤ ((p n:ℝ)*e n) * 2^n := by gcongr
    _ = (p n:ℝ) * (e n * 2^n) := by ring
    _ ≤ (p n:ℝ) * (D n * (q n:ℝ)) := by gcongr
    _ = _ := by ring

theorem tv_visible_iff (D : ℕ → ℕ) (he : Visible e) :
    Preserves (fun n f g => TVClose f g (D n) (e n)) ↔
      (∀ᶠ n in atTop, e n < 1) ∧ Precision D (fun _ => 1) := by
  constructor
  · intro h
    have ht : Transfer 1 (fun n f g => TVClose f g (D n) (e n)) batchSize := by
      intro F G hfg
      have hg : PolynomiallyBounded (fun n => size (G n)) := by
        apply (show PolynomiallyBounded (fun n => 6 * (n+1)^1) by fun_prop).mono
        filter_upwards [hfg] with n hn
        exact (Nat.le_add_right _ _).trans hn.1.size
      exact (h F G (hfg.mono fun _ hu => hu.2)).2.mpr (batch_poly_of_size hg)
    obtain ⟨hu,_,hp⟩ := (tv_unrestricted (by decide : 0 < 1) D he.nonneg).2.2.mp ht
    exact ⟨hu,he.scaled hp⟩
  rintro ⟨hu,hp⟩ F G h
  exact (hp.nearTranslate (F := F) (G := G)
    ((h.and hu).mono fun _ hn => hn.1.common hn.2)).comparable

theorem tv_visible_patches_iff (D : ℕ → ℕ) (he : Visible e) :
    (∀ F G : Tables, (∀ᶠ n in atTop, TVClose (F n) (G n) (D n) (e n)) →
      NearTranslate F G) ↔ (∀ᶠ n in atTop, e n < 1) ∧ Precision D (fun _ => 1) := by
  constructor
  · exact fun h => (tv_visible_iff D he).mp fun F G hf => (h F G hf).comparable
  rintro ⟨hu,hp⟩ F G h
  exact hp.nearTranslate ((h.and hu).mono fun _ hn => hn.1.common hn.2)

end Noise

end QGCT.Masking
