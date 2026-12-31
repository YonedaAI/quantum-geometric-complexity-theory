module

public import QGCT.Joint.Width

/-!
# Simultaneous eigenvectors in the original SAT witness space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

open QGCT.TensorPricing

theorem onto (f : Word → Bool) (n : ℕ) (b : Bool) :
    Function.Surjective (fun w : BitString n => sector f b w) := by
  intro i
  obtain ⟨w,_,hw⟩ := mem_image.mp i.property
  exact ⟨w,Subtype.ext hw⟩

def incidence (f : Word → Bool) (n : ℕ) (b : Bool) :
    Matrix (BitString n) (Sector f n b) ℂ :=
  Matrix.of fun w i => if sector f b w = i then 1 else 0

theorem rank_incidence (f : Word → Bool) (n : ℕ) (b : Bool) :
    (incidence f n b).rank = width f n b := by
  choose w hw using onto f n b
  let L : Matrix (Sector f n b) (BitString n) ℂ := Matrix.of fun i u =>
    if w i = u then 1 else 0
  have he : L * incidence f n b = 1 := by
    ext i j
    rw [Matrix.mul_apply,sum_eq_single_of_mem (w i) (mem_univ _)]
    · simp only [L,incidence,Matrix.of_apply,↓reduceIte,one_mul,hw,Matrix.one_apply]
    intro u _ hu
    simp [L,Ne.symm hu]
  apply le_antisymm (rank_le_card_width _)
  simpa only [he,rank_one,width] using rank_mul_le_right L (incidence f n b)

theorem cost {P : Type*} [PseudoMetricSpace P] (f : Word → Bool) (n : ℕ) (b : Bool)
    (x y : P) :
    IsLeast (networkPrices x y (incidence f n b)) (dist x y * bits (width f n b)) := by
  simpa only [twoSitePrice,rank_incidence] using optimal_networkPrice x y (incidence f n b)

def answer (f : Word → Bool) (n : ℕ) (b : Bool) (x w : BitString n) := replies f n b w x

theorem restricts (f : Word → Bool) (b : Bool) (x : BitString n) :
    Phase.matrix (answer f n b x) * incidence f n b =
      incidence f n b * Phase.matrix (phase f n b x) := by
  ext w i
  rw [Phase.matrix,Phase.matrix,diagonal_mul,mul_diagonal,incidence,of_apply]
  by_cases he : sector f b w = i
  · subst i; rw [ite_eq_left rfl,one_mul,mul_one]; rfl
  · rw [ite_eq_right he,zero_mul,mul_zero]

theorem agrees (x : BitString n) (hx : f (List.ofFn x) = b) :
    answer f n b x = Relay.row n (List.ofFn x) := by
  ext
  simp only [answer,replies,hx,↓reduceIte]
end QGCT.Joint
