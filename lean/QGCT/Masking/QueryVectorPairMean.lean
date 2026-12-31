module

public import QGCT.Masking.QueryVectorSupportRank

/-!
# A two-factor product inequality for one binary coordinate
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
namespace Fiber

open Real

variable {I J : Type*}

def rms (x y : ℝ) := √((x^2+y^2)/2)

theorem rms_sq (x y : ℝ) : rms x y ^ 2 = (x^2+y^2)/2 := Real.sq_sqrt (by positivity)

theorem rms_nonneg (x y : ℝ) : 0≤rms x y := Real.sqrt_nonneg _

theorem rms_same {x : ℝ} (hx : 0≤x) : rms x x = x := by
  rw [rms,show (x^2+x^2)/2 = x^2 by ring,Real.sqrt_sq hx]

theorem rms_two (a b c d : ℝ) : (a*b+c*d)/2 ≤ rms a c * rms b d := by
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nonneg ..) (rms_nonneg ..))
  rw [mul_pow,rms_sq,rms_sq]
  nlinarith only [sq_nonneg (a*d-c*b)]

theorem rms_small (f g : J → ℝ) (S : Finset J) (hs : #S≤2) :
    ((∏ i∈S, f i) + ∏ i∈S, g i)/2 ≤ ∏ i∈S, rms (f i) (g i) := by
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert i S hi _ =>
    rw [card_insert_of_notMem hi] at hs
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    cases S using Finset.induction_on with
    | empty =>
      have hh := rms_two (f i) 1 (g i) 1
      simpa [rms_same (by norm_num : (0:ℝ)≤1)] using hh
    | @insert j T hj =>
      rw [card_insert_of_notMem hj] at hs
      have ht : T = ∅ := card_eq_zero.mp (by omega)
      rw [ht]
      simpa using rms_two (f i) (f j) (g i) (g j)

theorem rms_product (f g : J → ℝ) (S T : Finset J) (hf : ∀ i∈S, 0≤f i)
    (ht : T⊆S) (hh : #T≤2) (he : ∀ i∈S, i∉T → f i = g i) :
    ((∏ i∈S, f i) + ∏ i∈S, g i)/2 ≤ ∏ i∈S, rms (f i) (g i) := by
  have hg : (∏ i∈S \ T, g i) = ∏ i∈S \ T, f i := by
    apply prod_congr rfl
    exact fun i hi => (he i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).symm
  have hu : (∏ i∈S \ T, rms (f i) (g i)) = ∏ i∈S \ T, f i := by
    apply prod_congr rfl
    intro i hi
    rw [← he i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2,rms_same (hf _ (mem_sdiff.mp hi).1)]
  rw [← prod_sdiff ht,← prod_sdiff ht,← prod_sdiff ht,hg,hu,
    ← mul_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (rms_small f g T hh)
    (prod_nonneg fun i hi => hf i (mem_sdiff.mp hi).1)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
