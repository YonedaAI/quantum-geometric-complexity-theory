module

public import QGCT.Masking.QueryVectorAdaptive

/-!
# Mixed signed moments of arbitrary local readouts
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

def character (xs : Fin d → I) (f : I → Bool) := ∏ i, sign (f (xs i))

theorem character_abs (xs : Fin d → I) (f : I → Bool) : |character xs f| = 1 := by
  have hh (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  simp [character,Finset.abs_prod,hh]

theorem character_supported (xs : Fin d → I) (f g : I → Bool)
    (h : ∀ i ∈ univ.image xs, f i = g i) : character xs f = character xs g :=
  prod_congr rfl fun _ hv => congrArg sign (h _ (mem_image_of_mem xs hv))

variable (R : Reader I n j c)

def marked (xs : Fin d → I) := univ.image (R.site ∘ xs)

theorem char_bound (F G : BitString n → BitString j) (xs : Fin d → I) (a : Fin c → BitString n) :
    |character xs (R.row F a) - character xs (R.row G a)| ≤
      2*collisions F G (marked R xs) a := by
  rcases R.coupling F G (marked R xs) a with hh|hh
  · have ht : character xs (R.row F a) = character xs (R.row G a) :=
      prod_congr rfl fun i hi => congrArg sign (hh _ (mem_image_of_mem (R.site ∘ xs) hi))
    rw [ht,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (collision_nonneg ..)
  apply (abs_sub ..).trans
  rw [character_abs,character_abs]
  linarith only [hh]

theorem char_sum (F G : BitString n → BitString j) (xs : Fin d → I) :
    |R.observed F (character xs) - R.observed G (character xs)| ≤
      2*c*(#(marked R xs):ℝ)*edits F G/2^n * (2^n)^c := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),Reader.observed,Reader.observed,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ _ => char_bound R F G xs _)) (by positivity : 0≤(2:ℝ)^n)).trans
  rw [← mul_sum,mul_assoc,collision_sum]
  exact le_of_eq (by ring)

theorem char_uniform (F G : BitString n → BitString j) {l : ℕ} (hl : l≤d) (xs : Fin l → I) :
    |R.observed F (character xs) - R.observed G (character xs)| ≤
      2*c*(d:ℝ)*edits F G/2^n * (2^n)^c := by
  have hh : #(marked R xs) ≤ d := card_image_le.trans (by simpa using hl)
  exact (char_sum R F G xs).trans (by gcongr)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
