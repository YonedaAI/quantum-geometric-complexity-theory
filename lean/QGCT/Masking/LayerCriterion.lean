module

public import QGCT.Masking.LayerRepair

/-!
# Sharp variable-degree criteria below polynomially sublinear orders

The degree allowance is positive and may oscillate. The measurement
order D satisfies D^(k+1) ≤ n^k eventually for some fixed k. Polynomial
preservation is equivalent to bounded degree, pointwise order at least
2^R, and polynomial raw tolerance divided by the order. A single sign
tensor requires eventual even order as well.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise Filter

namespace Layers

variable {R T D : ℕ → ℕ} {e : ℕ → ℝ}

def Conditions (R D : ℕ → ℕ) (e : ℕ → ℝ) :=
  Bounded R ∧ (∀ᶠ n in atTop, 2^(R n) ≤ D n) ∧ Precision D e

theorem half (hr : ∀ᶠ n in atTop, 0 < R n) :
    Threshold R (fun n => D n/2) e ↔ Conditions R D e := by
  constructor
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨h,h₁.mono (fun n hn => hn.trans (Nat.mul_div_le _ _)),
      h₂.mul 1 (Eventually.of_forall fun _ => by omega)⟩
  rintro ⟨h,h₁,h₂⟩
  have hh : ∀ᶠ n in atTop, 2^(R n) ≤ 2*(D n/2) := by
    filter_upwards [hr,h₁] with n hn hy
    obtain ⟨r,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [he,pow_succ] at hy ⊢
    omega
  refine ⟨h,hh,h₂.mul 3 ?_⟩
  filter_upwards [hh] with n hn
  have : 0 < 2^(R n) := by positivity
  omega

theorem single (hr : ∀ᶠ n in atTop, 0 < R n) :
    Threshold R (fun n => effective (D n)) e ↔
      (∀ᶠ n in atTop, Even (D n)) ∧ Conditions R D e := by
  rw [← half hr]
  constructor
  · rintro ⟨h,h₁,h₂⟩
    have he : ∀ᶠ n in atTop, Even (D n) := by
      filter_upwards [h₁] with n hn
      by_contra hh
      simp [effective,hh] at hn
    exact ⟨he,h,(h₁.and he).mono (fun _ hn => by simpa [effective,hn.2] using hn.1),
      h₂.mul 1 (he.mono fun _ hn => by simp [effective,hn])⟩
  rintro ⟨he,h,h₁,h₂⟩
  exact ⟨h,(h₁.and he).mono (fun _ hn => by simpa [effective,hn.2] using hn.1),
    h₂.mul 1 (he.mono fun _ hn => by simp [effective,hn])⟩

variable (hr : ∀ᶠ n in atTop, 0 < R n) (hd : PowerOrder D) (he : ∀ᶠ n in atTop, 0 ≤ e n)
include hr hd he

theorem tv_criterion :
    Criterion R (fun n f g => TVClose f g (D n) (e n)) (Conditions R D e) := by
  rw [← half hr]
  exact criterion hr hd (Absorbs.tv D he) (Measures.tv D he)
    (hd.poly.mono_of_le fun _ => Nat.div_le_self _ _) he

theorem entry_criterion :
    Criterion R (fun n f g => EntryClose f g (D n) (e n)) (Conditions R D e) := by
  rw [← half hr]
  exact criterion hr hd (Absorbs.entries D he) (Measures.entries D he)
    (hd.poly.mono_of_le fun _ => Nat.div_le_self _ _) he

theorem single_criterion :
    Criterion R (fun n f g => SingleClose f g (D n) (e n))
      ((∀ᶠ n in atTop, Even (D n)) ∧ Conditions R D e) := by
  rw [← single hr]
  exact criterion hr hd (Absorbs.single D he) (Measures.single D he)
    (hd.poly.mono_of_le fun n => by
      change effective (D n) ≤ D n
      unfold effective;split <;> omega) he

end Layers

end QGCT.Masking
