module

public import QGCT.Quantum.SatFlowResidual

/-!
# Joint information and the number of possible traces
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {I K : Type} [Fintype I] {Z : BitString n → I} {θ : BitString n → K}

open Real

lemma reciprocal_sum (θ : BitString n → K) (A : Finset (BitString n)) :
    (∑ x ∈ A, ((level θ A x).card:ℝ)⁻¹) = (A.image θ).card := by
  have ht : ∀ x ∈ A, θ x ∈ A.image θ := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to ht]
  have he (j) (hj : j ∈ A.image θ) :
      (∑ x ∈ A with θ x = j, ((level θ A x).card:ℝ)⁻¹) = 1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    have hr (x) (hx : x ∈ A.filter fun z => θ z = θ y) :
        ((level θ A x).card:ℝ)⁻¹ = ((level θ A y).card:ℝ)⁻¹ := by
      rw [level,(mem_filter.mp hx).2]
      rfl
    rw [sum_congr rfl hr,sum_const,nsmul_eq_mul]
    apply mul_inv_cancel₀
    exact_mod_cast (level_pos θ hy).ne'
  rw [sum_congr rfl he]
  simp

lemma info_support (hs : (A.image θ).card ≤ 2^m) : info θ A ≤ m * A.card := by
  have hp (x) (hx : x ∈ A) :
      log A.card - log (level θ A x).card - m * log 2 ≤
        A.card / (2:ℝ)^m * ((level θ A x).card:ℝ)⁻¹ - 1 := by
    have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
    have hl : (0:ℝ) < (level θ A x).card := by exact_mod_cast level_pos θ hx
    apply le_trans _ (log_le_sub_one_of_pos (by positivity))
    rw [log_mul (by positivity) (by positivity),log_inv,
      log_div ha.ne' (by positivity),log_pow]
    exact le_of_eq (by ring)
  have h := sum_le_sum hp
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,reciprocal_sum,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at h
  have hi : A.card / (2:ℝ)^m * (A.image θ).card ≤ A.card := by
    have hu : ((A.image θ).card:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hs
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A.card/(2:ℝ)^m)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  rw [info,div_le_iff₀ (log_pos (by norm_num))]
  linarith only [h,hi]

lemma entropy_support (hs : (univ.image θ).card ≤ 2^m) : entropy θ ≤ m := by
  rw [entropy,div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  simpa only [card_univ,SatTrace.words,Nat.cast_pow,Nat.cast_ofNat] using info_support hs

lemma entropy_alphabet [Fintype K] (θ : BitString n → K) (hs : Fintype.card K ≤ 2^m) :
    entropy θ ≤ m :=
  entropy_support ((card_le_univ _).trans hs)

lemma conditional_support (hs : ∀ i, ((block Z i).image θ).card ≤ 2^m) :
    conditional θ Z ≤ m := by
  rw [conditional,div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)]
  exact (sum_le_sum fun i _ => info_support (hs i)).trans_eq (by rw [← mul_sum,sum_block])

lemma level_mem {x y : BitString n} :
    y ∈ level θ A x ↔ y ∈ A ∧ θ y = θ x := mem_filter

lemma information_le (θ : BitString n → K) (Z : BitString n → I) :
    entropy θ ≤ entropy Z + conditional θ Z := by
  rw [← chain,entropy,entropy]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold info
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  apply sub_le_sub_left
  refine sum_le_sum fun x hx => log_le_log
    (by exact_mod_cast level_pos (fun y => (Z y,θ y)) hx) ?_
  exact Nat.cast_le.mpr (card_le_card fun y hy =>
    level_mem.mpr ⟨mem_univ _,congrArg Prod.snd (level_mem.mp hy).2⟩)

end QGCT.Quantum.SatFlow
