module

public import QGCT.Masking.RigidityFourier

/-!
# What one even tensor fixes in the spectrum

Repeating an input in pairs recovers all shorter even tensors.
After transforming, equality imposes an equality of coefficient
products for every short even relation, in particular equality
of the squared coefficients.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Rigidity

variable {n k ℓ : ℕ} {f g : BooleanFunction n}

theorem zmoment_extend (f : BooleanFunction n) (xs : Fin ℓ → BitString n) (d : ℕ) :
    zmoment f (Fin.append xs (fun _ : Fin (2*d) => fun _ => false)) = zmoment f xs := by
  apply sum_congr rfl
  intro a _
  rw [Fin.prod_univ_add]
  simp [Fin.append_left,Fin.append_right,pow_mul]

theorem lower_zmoment (h : EvenAgreement f g k) (hle : ℓ ≤ 2*k) (he : Even ℓ)
    (xs : Fin ℓ → BitString n) : zmoment f xs = zmoment g xs := by
  have ha (d : ℕ) (hd : d = 2*k) (ys : Fin d → BitString n) : zmoment f ys = zmoment g ys := by
    subst d
    apply Int.cast_injective (α := ℝ)
    rw [zmoment_cast,zmoment_cast,h]
  obtain ⟨r,hr⟩ := he
  rw [← zmoment_extend f xs (k-r), ← zmoment_extend g xs (k-r)]
  exact ha _ (by omega) _

theorem coeff_product (h : EvenAgreement f g k) (hle : ℓ ≤ 2*k) (he : Even ℓ)
    (w : Fin ℓ → BitString n) (hw : ∀ a, ∏ i, chi (w i) a = 1) :
    ∏ i, coeff f (w i) = ∏ i, coeff g (w i) := by
  apply mul_left_cancel₀ (by positivity : (2 : ℤ)^n ≠ 0)
  rw [← tensor_coeff f w hw,← tensor_coeff g w hw]
  exact sum_congr rfl fun xs _ => congrArg (· * _) (lower_zmoment h hle he xs)

theorem coeff_product_set (h : EvenAgreement f g k) (S : Finset (BitString n))
    (hle : S.card ≤ 2*k) (he : Even S.card) (hw : ∀ a, ∏ w ∈ S, chi w a = 1) :
    ∏ w ∈ S, coeff f w = ∏ w ∈ S, coeff g w := by
  let w (i : Fin S.card) := (S.equivFin.symm i).val
  have hh (F : BitString n → ℤ) : ∏ i, F (w i) = ∏ x ∈ S, F x := by
    rw [← prod_coe_sort S F]
    exact Fintype.prod_equiv S.equivFin.symm (fun i => F (w i)) (fun x => F x.val) fun _ => rfl
  rw [← hh (coeff f),← hh (coeff g)]
  exact coeff_product h hle he w fun a => (hh (fun x => chi x a)).trans (hw a)

theorem coeff_square (hk : 0 < k) (h : EvenAgreement f g k) (w : BitString n) :
    coeff f w ^ 2 = coeff g w ^ 2 := by
  have hh := coeff_product h (show 2 ≤ 2*k by omega) (even_two)
    (fun _ => w) (by intro; simp)
  simpa using hh

def spectrum (f : BooleanFunction n) := univ.filter fun w => coeff f w ≠ 0

@[simp] theorem mem_spectrum (f : BooleanFunction n) (w : BitString n) :
    w ∈ spectrum f ↔ coeff f w ≠ 0 := by simp [spectrum]

def toggle (f g : BooleanFunction n) (w : BitString n) := decide (coeff f w ≠ coeff g w)

theorem coeff_toggle (hk : 0 < k) (h : EvenAgreement f g k) (w : BitString n) :
    coeff g w = coeff f w * zs (toggle f g w) := by
  by_cases he : coeff f w = coeff g w
  · simp [toggle,he]
  have hh := (sq_eq_sq_iff_eq_or_eq_neg.mp (coeff_square hk h w)).resolve_left he
  rw [toggle,decide_eq_true he,zs_true,mul_neg_one]
  omega

theorem spectrum_eq (hk : 0 < k) (h : EvenAgreement f g k) : spectrum f = spectrum g := by
  ext w
  rw [mem_spectrum,mem_spectrum,coeff_toggle hk h]
  cases toggle f g w <;> simp

theorem no_short_relation (hk : 0 < k) (h : EvenAgreement f g k)
    (S : Finset (BitString n)) (hs : S ⊆ spectrum f)
    (he : Even S.card) (hw : ∀ a, ∏ w ∈ S, chi w a = 1)
    (hu : ∏ w ∈ S, zs (toggle f g w) = -1) :
    2*k + 2 ≤ S.card := by
  suffices 2*k < S.card by obtain ⟨d,hd⟩ := he; omega
  by_contra! hl
  have hh := coeff_product_set h S hl he hw
  have hp : ∏ w ∈ S, coeff f w ≠ 0 :=
    prod_ne_zero_iff.mpr fun w hW => (mem_spectrum _ _).mp (hs hW)
  simp only [coeff_toggle hk h,prod_mul_distrib,hu,mul_neg_one] at hh
  omega

end Rigidity

end QGCT.Masking
