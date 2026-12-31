module

public import QGCT.Holography.Separation

/-!
# A single complementary character measurement
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Holography

open Matrix
open scoped ComplexConjugate
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {V : E → Matrix A I ℂ} {X Y : Matrix I I ℂ}

open Langlands.Arithmetic

variable {J : Type*}

def sign (F : J → I → Bool) (S : Finset J) (i : I) := walsh (fun j => F j i) S
def probe (F : J → I → Bool) (S : Finset J) : Matrix I I ℂ :=
  Matrix.of fun i j => sign F S i * sign F S j / (Fintype.card I : ℂ)

omit [Fintype I] [DecidableEq I] in
theorem sign_sq (F : J → I → Bool) (S : Finset J) (i : I) : sign F S i ^ 2 = 1 :=
  walsh_sq _ _

omit [Fintype I] [DecidableEq I] in
theorem sign_conj (F : J → I → Bool) (S : Finset J) (i : I) :
    star (sign F S i) = sign F S i := by
  rcases sq_eq_one_iff.mp (sign_sq F S i) with h|h <;> simp [h]

omit [DecidableEq I] in
theorem probe_hermitian (F : J → I → Bool) (S : Finset J) :
    (probe F S)ᴴ = probe F S := by
  ext i j
  simp only [probe,conjTranspose_apply,of_apply,star_div₀,star_mul,sign_conj,star_natCast]

omit [DecidableEq I] in
theorem probe_nonzero (F : J → I → Bool) (S : Finset J) (i j : I) :
    probe F S i j ≠ 0 := by
  have : Nonempty I := ⟨i⟩
  have hh (a : I) : sign F S a ≠ 0 := by
    intro h
    simpa [h] using sign_sq F S a
  exact div_ne_zero (mul_ne_zero (hh i) (hh j)) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

omit [DecidableEq I] in
theorem probe_idem (F : J → I → Bool) (S : Finset J) :
    probe F S * probe F S = probe F S := by
  ext i j
  have : Nonempty I := ⟨i⟩
  let n : ℂ := Fintype.card I
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (k : I) : probe F S i k * probe F S k j =
      probe F S i j / n := by
    simp only [probe,of_apply,show (Fintype.card I : ℂ) = n from rfl]
    field_simp
    linear_combination sign F S i * sign F S j * sign_sq F S k
  rw [Matrix.mul_apply]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  change n * (_ / n) = _
  rw [mul_div_cancel₀ _ hn]

omit [DecidableEq I] in
theorem probe_trace [Nonempty I] (F : J → I → Bool) (S : Finset J) :
    (probe F S).trace = 1 := by
  simp only [Matrix.trace,diag_apply,probe,of_apply,←sq,sign_sq,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem all_iff [Fintype E] {F : J → I → Bool} (hs : Separates F) (S : Finset J) :
    (∀ X, Recovers V X) ↔ Resolves V F ∧ Recovers V (probe F S) := by
  refine ⟨fun h => ⟨fun _ => h _,h _⟩,?_⟩
  rintro ⟨h,hc⟩
  exact (h.labels hs).full hc (probe_nonzero F S)
end QGCT.Holography
