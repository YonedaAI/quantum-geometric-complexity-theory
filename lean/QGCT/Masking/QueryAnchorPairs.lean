module

public import QGCT.Masking.QueryAnchorParity

/-!
# Pair data resolve every ambiguously signed singleton

Summing the translated pair correlations yields the square of the
singleton correlation. The possible one-row ambiguity would reverse
a sign after adding one. Both identities can hold only at equality.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Witness

variable {n d : ℕ} {f g : BooleanFunction n}

def bias (f : BooleanFunction n) : ℂ := ∑ x, phaseSign (f x)

theorem singleton_bias (f : BooleanFunction n) :
    bias f = (2:ℂ)^n - 2 * mass f {origin n} := by
  rw [← mass_trace]
  simp [walshMoment,QGCT.Langlands.Arithmetic.walsh,translates,bias]

def pair (f : BooleanFunction n) (y : BitString n) : ℂ :=
  ∑ a, phaseSign (f a) * phaseSign (f (shift a y))

theorem pair_sum (f : BooleanFunction n) :
    ∑ y, pair f y = bias f ^ 2 := by
  have hh (x : BitString n) : ∑ y, phaseSign (f (shift x y)) = bias f :=
    Equiv.sum_comp (Rigidity.translate x) (fun y => phaseSign (f y))
  unfold pair
  rw [sum_comm]
  simp only [← mul_sum,hh,← sum_mul,bias,sq]

theorem pair_zero (f : BooleanFunction n) :
    pair f (origin n) = (2:ℂ)^n := by
  simp [pair,← sq,phaseSign_sq,BitString]

theorem pair_value (f : BooleanFunction n) {y : BitString n} (hy : y ≠ origin n) :
    pair f y = (2:ℂ)^n - 2 * mass f {origin n,y} := by
  rw [← mass_trace]
  simp [pair,walshMoment,QGCT.Langlands.Arithmetic.walsh,translates,Ne.symm hy]

theorem recover_bias (h : ∀ S : Finset (BitString n), #S ≤ 2 → Ambiguous f g S) :
    mass f {origin n} = mass g {origin n} := by
  have hh (y : BitString n) : pair f y = pair g y := by
    by_cases hy : y = origin n
    · rw [hy,pair_zero,pair_zero]
    have hs : #({origin n,y} : Finset (BitString n)) = 2 := by simp [Ne.symm hy]
    rw [pair_value f hy,pair_value g hy,(h _ hs.le).even (by rw [hs]; exact even_two)]
  have he : bias f ^ 2 = bias g ^ 2 := by rw [← pair_sum,← pair_sum,funext hh]
  have hb : bias f ≠ -bias g ∨ mass f {origin n} = mass g {origin n} := by
    rcases h {origin n} (by simp) with hx|hx
    · exact Or.inr hx
    have ha : (mass f {origin n}:ℂ) + mass g {origin n} = 2^n+1 := by exact_mod_cast hx
    left
    rw [singleton_bias,singleton_bias]
    intro h'
    have h₀ : (2:ℂ) = 0 := by linear_combination -2*ha - h'
    norm_num at h₀
  rcases hb with hb|hb
  · have hi := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right hb
    rw [singleton_bias,singleton_bias] at hi
    exact Nat.cast_injective (R := ℂ) (show (mass f {origin n}:ℂ) = mass g {origin n} by
      linear_combination -hi/2)
  exact hb

theorem recover_counts (hd : 2 ≤ d)
    (h : ∀ S : Finset (BitString n), #S ≤ d → Ambiguous f g S) :
    ∀ S : Finset (BitString n), #S ≤ d → mass f S = mass g S :=
  fun S hs => (h S hs).all (recover_bias (fun U hU => h U (hU.trans hd)))

theorem recover_moments (hd : 2 ≤ d)
    (h : ∀ S : Finset (BitString n), #S ≤ d → Ambiguous f g S) :
    Recovery.distinct n d f = Recovery.distinct n d g := by
  funext S
  apply Complex.ofReal_injective
  change (moment f (fun i => (S.val.equivFin.symm i).val):ℂ) =
    (moment g (fun i => (S.val.equivFin.symm i).val):ℂ)
  rw [← translates_walsh,← translates_walsh,mass_trace,mass_trace,
    recover_counts hd h _ S.property]

end Coherent.Witness

end QGCT.Masking
