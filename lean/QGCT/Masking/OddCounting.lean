module

public import QGCT.Masking.OddTranslate
public import QGCT.Masking.OddCircuit
public import QGCT.Masking.Padding

/-!
# Lower bounds on the size of a translated-moment class

The same reference function has three nested matching classes. An
involution per sample matches the normalized masks. Arbitrary matching
permutations also allow translations of the address. A single even
tensor additionally allows either value of the mask at zero.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n m k ℓ : ℕ}

/-- Equality of the single tensor of order `2*k`, with repetitions. -/
def EvenAgreement (f g : BooleanFunction n) (k : ℕ) : Prop :=
  ∀ xs : Fin (2*k) → BitString n, moment f xs = moment g xs

theorem moment_pad (p : ℕ) (f : BooleanFunction n) (xs : Fin ℓ → BitString (n+p)) :
    moment (pad p f) xs = (2 : ℝ)^p * moment f (front n p ∘ xs) := by
  let e : BitString (n+p) ≃ BitString n × BitString p :=
    ⟨fun x => (front n p x,back n p x), fun u => Fin.append u.1 u.2,append_front_back,
      fun u => by simp⟩
  have he : moment (pad p f) xs = ∑ a : BitString n × BitString p,
      ∏ i, sign (f (shift a.1 (front n p (xs i)))) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [he,Fintype.sum_prod_type,moment,mul_sum]
  simp [BitString]

theorem Agreement.pad {f g : BooleanFunction n} (h : Agreement f g k) (p : ℕ) :
    Agreement (pad p f) (pad p g) k := by
  intro ℓ hℓ xs
  rw [moment_pad,moment_pad,h _ hℓ]

theorem EvenAgreement.pad {f g : BooleanFunction n} (h : EvenAgreement f g k) (p : ℕ) :
    EvenAgreement (pad p f) (pad p g) k := by
  intro xs
  rw [moment_pad,moment_pad,h]

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] (b : BinaryBasis m K) (r : Fin m)

theorem many_odd_samples (k : ℕ) :
    2^(2^m-1) ≤ {f : BooleanFunction (k*m+m) | SampleAgreement f (oddBit b r k) (2*k)}.ncard := by
  let u : FreeMask m → BooleanFunction (k*m+m) := oddMasked b r k ∘ anchored
  have hu : Function.Injective u := (oddMasked_injective b r k).comp anchored_injective
  rw [← card_freeMask m, ← Set.ncard_range_of_injective hu]
  apply Set.ncard_mono
  rintro _ ⟨f,rfl⟩
  simpa only [u,Function.comp_apply,Set.mem_ofPred_eq,oddMasked_false] using
    odd_sample_agreement b r k (anchored f) (fun _ => false) (anchored_zero _)

theorem many_odd_agreements (hk : 0 < k) :
    2^(2^m-1+m) ≤ {f : BooleanFunction (k*m+m) | Agreement f (oddBit b r k) (2*k)}.ncard := by
  have hc : (Set.range (anchoredTranslate b r k)).ncard = 2^(2^m-1+m) := by
    rw [Set.ncard_range_of_injective (anchoredTranslate_injective b r hk), Nat.card_prod,
      card_freeMask,pow_add,Nat.mul_comm]
    simp [Nat.card_eq_fintype_card,BitString]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨u,rfl⟩
  exact anchoredTranslate_agreement b r k u

theorem many_odd_even_agreements (hk : 0 < k) :
    2^(2^m+m) ≤ {f : BooleanFunction (k*m+m) | EvenAgreement f (oddBit b r k) k}.ncard := by
  have hc : (Set.range (translatedOdd b r k)).ncard = 2^(2^m+m) := by
    rw [Set.ncard_range_of_injective (translatedOdd_injective b r hk), Nat.card_prod,
      pow_add,Nat.mul_comm]
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨u,rfl⟩ xs
  rw [translatedOdd,moment_translate]
  exact odd_even_moment b r _ _

/-- All three lower bounds survive padding, with no extra gates. -/
theorem odd_matching_families (hm : 0 < m) (hk : 0 < k) (hfit : k*m+m ≤ n) :
    ∃ g : BooleanFunction n, complexity interpretation (single g) ≤ oddCost m k ∧
      2^(2^m-1) ≤ {f : BooleanFunction n | SampleAgreement f g (2*k)}.ncard ∧
      2^(2^m-1+m) ≤ {f : BooleanFunction n | Agreement f g (2*k)}.ncard ∧
      2^(2^m+m) ≤ {f : BooleanFunction n | EvenAgreement f g k}.ncard := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨b,hb⟩ := exists_power_word m
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hfit
  refine ⟨pad p (oddBit b 0 k), (complexity_pad _ _).trans (complexity_oddBit b hb 0 k),
    ?_,?_,?_⟩
  · have hc := many_odd_samples b 0 k
    rw [← Set.ncard_image_of_injective _ (pad_injective _ p)] at hc
    apply hc.trans
    apply Set.ncard_mono
    rintro _ ⟨f,hf,rfl⟩
    exact SampleAgreement.pad hf p
  · have hc := many_odd_agreements b 0 hk
    rw [← Set.ncard_image_of_injective _ (pad_injective _ p)] at hc
    apply hc.trans
    apply Set.ncard_mono
    rintro _ ⟨f,hf,rfl⟩
    exact Agreement.pad hf p
  · have hc := many_odd_even_agreements b 0 hk
    rw [← Set.ncard_image_of_injective _ (pad_injective _ p)] at hc
    apply hc.trans
    apply Set.ncard_mono
    rintro _ ⟨f,hf,rfl⟩
    exact EvenAgreement.pad hf p

end QGCT.Masking
