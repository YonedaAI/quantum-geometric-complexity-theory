module

public import QGCT.Masking.QueryWitnessArithmetic

/-!
# The parity of the number of negative translated rows

Adding one constant positive row turns a possible sign loss into an
ambiguity between counts summing to N+1. For even-sized marks the
two row counts are both even. For odd-sized marks their parity is
fixed by the corresponding singleton-mark count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.GeometricComplexity QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Witness

open Fingerprint

variable {n : ℕ} {f g : BooleanFunction n} {S : Finset (BitString n)}

def mass (f : BooleanFunction n) (S : Finset (BitString n)) :=
  Phase.count (parityProbe (translates f) S)

theorem mass_le (f : BooleanFunction n) (S : Finset (BitString n)) : mass f S ≤ 2^n :=
  (card_le_univ _).trans_eq (Moments.rows n)

theorem mass_trace (f : BooleanFunction n) (S : Finset (BitString n)) :
    walshMoment (translates f) univ S = (2:ℂ)^n - 2 * mass f S := by
  rw [← trace_parityProbe,Phase.trace_eq,Moments.rows]
  push_cast
  rfl

def product (f : BooleanFunction n) := ∏ x, phaseSign (f x)

theorem product_square (f : BooleanFunction n) : product f ^ 2 = 1 := by
  rw [product,← prod_pow]
  exact prod_eq_one fun _ _ => phaseSign_sq _

theorem mass_product (f : BooleanFunction n) (S : Finset (BitString n)) :
    (-1:ℂ) ^ mass f S = product f ^ #S := by
  have he (x : BitString n) : ∏ a, phaseSign (translates f a x) = product f :=
    Fintype.prod_equiv (Rigidity.translate x) _ (fun y => phaseSign (f y)) (fun a =>
      by rw [Rigidity.translate_apply,translates,shift_comm a x])
  have hh : (-1:ℂ)^mass f S = ∏ a, phaseSign (parityProbe (translates f) S a) := by
    rw [mass,Phase.count,Quantum.accepting,← prod_const,prod_filter]
    rfl
  rw [hh]
  simp only [phaseSign_parityProbe,QGCT.Langlands.Arithmetic.walsh]
  rw [prod_comm]
  simp only [he,prod_const]

def Ambiguous (f g : BooleanFunction n) (S : Finset (BitString n)) : Prop :=
  mass f S = mass g S ∨ mass f S + mass g S = 2^n+1

theorem Ambiguous.unique (h : Ambiguous f g S) (hp : product f ^ #S = product g ^ #S) :
    mass f S = mass g S := by
  rcases h with h|h
  · exact h
  rcases n with _|n
  · have hf := mass_le f S
    have hg := mass_le g S
    simp only [pow_zero] at h hf hg
    omega
  have ht : (-1:ℂ)^(mass f S + mass g S) = 1 := by
    rw [pow_add,mass_product,mass_product,hp,← sq,← pow_mul,mul_comm,pow_mul,product_square,one_pow]
  rw [h,pow_succ,pow_succ',pow_mul] at ht
  norm_num at ht

theorem Ambiguous.even (h : Ambiguous f g S) (he : Even #S) : mass f S = mass g S := by
  apply h.unique
  obtain ⟨r,hr⟩ := he
  rw [hr,← two_mul,pow_mul,pow_mul,product_square,product_square]

theorem Ambiguous.all (h : Ambiguous f g S)
    (ht : mass f {origin n} = mass g {origin n}) : mass f S = mass g S := by
  have hh (u : BooleanFunction n) : (-1:ℂ)^mass u {origin n} = product u := by
    simpa using mass_product u {origin n}
  exact h.unique (by rw [← hh f,← hh g,ht])

end Coherent.Witness

end QGCT.Masking
