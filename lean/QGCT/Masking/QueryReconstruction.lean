module

public import QGCT.Masking.QueryArithmetic

/-!
# A linear formula for arbitrary coherent acceptance probabilities

The experiment fixes the coefficients independently of the table.
Only first coefficients of wire Euler products with at most twice
as many marked positions as queries occur. The formula can be large.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology

namespace Coherent

variable {n d : ℕ} {u : BooleanFunction n → ℂ}

def Fourier (u : BooleanFunction n → ℂ) (S : Finset (BitString n)) :=
  ∑ f, u f * walsh f S

def masks (n d : ℕ) := (univ : Finset (BitString n)).powerset.filter (fun S => #S ≤ d)

def swapAt (i : BitString n) (f : BooleanFunction n) : BooleanFunction n :=
  fun j => if j = i then !(f j) else f j

theorem swapAt_inv (i : BitString n) : Function.Involutive (swapAt i) := by
  intro f
  funext j
  by_cases h : j = i <;> simp [swapAt,h]

theorem swapAt_walsh (f : BooleanFunction n) {i : BitString n}
    {S : Finset (BitString n)} (hi : i ∈ S) : walsh (swapAt i f) S = -walsh f S := by
  unfold walsh
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j => phaseSign (f j)) hi]
  have he : phaseSign (swapAt i f i) = -phaseSign (f i) := by
    cases h : f i <;> simp [swapAt,h,phaseSign]
  rw [he,neg_mul]
  exact congrArg (fun z => -(phaseSign (f i) * z)) (prod_congr rfl
    fun j hj => by simp [swapAt,(mem_erase.mp hj).1])

theorem Expansion.vanishes (hu : Expansion d u) (S : Finset (BitString n)) (hs : d < #S) :
    Fourier u S = 0 := by
  induction hu with
  | add _ _ ih ih' => simp only [Fourier,add_mul,sum_add_distrib] at *;rw [ih,ih',zero_add]
  | supported p T ht hp =>
    obtain ⟨i,hi,hn⟩ := not_subset.mp (fun h => hs.not_ge ((card_le_card h).trans ht))
    have he : Fourier p S = -Fourier p S := by
      rw [Fourier,← sum_neg_distrib]
      apply Fintype.sum_equiv ((swapAt_inv i).toPerm _)
      intro f
      have hh : p (swapAt i f) = p f := hp _ _ (fun j hj =>
        by simp [swapAt,show j ≠ i from fun he => hn (he ▸ hj)])
      change _ = -(p (swapAt i f) * walsh (swapAt i f) S)
      rw [hh,swapAt_walsh _ hi,mul_neg,neg_neg]
    linear_combination (norm := ring) he/2

theorem Expansion.invert (hu : Expansion d u) (f : BooleanFunction n) :
    ∑ S ∈ masks n d, Fourier u S * walsh f S =
      (2:ℂ)^Fintype.card (BitString n) * u f := by
  have he : ∑ S ∈ masks n d, Fourier u S * walsh f S =
      ∑ S ∈ (univ : Finset (BitString n)).powerset, Fourier u S * walsh f S := by
    apply sum_subset (filter_subset _ _)
    intro S hs hn
    rw [hu.vanishes S (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hs,h⟩)),zero_mul]
  rw [he]
  simp only [Fourier,sum_mul,mul_assoc]
  rw [sum_comm]
  have ht (g : BooleanFunction n) : (∀ i ∈ univ, g i = f i) ↔ g = f := by simp [funext_iff]
  simp only [← mul_sum,walsh_orthogonality,ht,card_univ]
  simp [mul_ite]
  ring

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

theorem global_sum (hu : Expansion d u) (f : BooleanFunction n) :
    ∑ S ∈ masks n d, Fourier u S * coeff 1 (wireL h s (translates f) S) =
      (Nat.card K : ℂ) * (2:ℂ)^Fintype.card (BitString n) * ∑ a, u (translates f a) := by
  simp only [coeff_one_wireL,mul_left_comm (Fourier u _) (_ : ℂ),← mul_sum]
  rw [mul_assoc]
  apply congrArg ((Nat.card K:ℂ) * ·)
  simp only [walshMoment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => hu.invert _

theorem acceptance {Z : Type*} [Fintype Z] (t : ℕ)
    (x : Space n Z) (U : Gates n Z) (A : Module.End ℂ (Space n Z)) :
    ∃ c : Finset (BitString n) → ℂ, ∀ f : BooleanFunction n,
      total f x U A t =
        (∑ S ∈ masks n (2*t), c S * coeff 1 (∏' P : Place K,
          (probeFactor h s (parityProbe (translates f) S) P)⁻¹)).re := by
  let u : BooleanFunction n → ℂ := fun f =>
    inner ℂ (queryRun x U (bitOracle Z f) t) (A (queryRun x U (bitOracle Z f) t))
  have hu : Expansion (2*t) u := expansion_inner (expansion_state x U t) A
  let C := (Nat.card K:ℂ) * (2:ℂ)^Fintype.card (BitString n)
  have hc : C ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (pow_ne_zero _ (by norm_num))
  refine ⟨fun S => C⁻¹ * Fourier u S,fun f => ?_⟩
  simp only [probe_euler_product,mul_assoc C⁻¹,← mul_sum]
  have hh := global_sum h s hu f
  unfold wireL at hh
  rw [hh]
  change _ = (C⁻¹ * (C * ∑ a, u (translates f a))).re
  rw [inv_mul_cancel_left₀ hc,Complex.re_sum]
  rfl

end Coherent

end QGCT.Masking
