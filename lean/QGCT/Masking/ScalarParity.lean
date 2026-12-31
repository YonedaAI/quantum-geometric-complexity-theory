module

public import QGCT.Masking.ScalarTradeoff

/-!
# Odd multiplicities and unsigned probes without repetitions

A product of signs depends only on the positions with odd multiplicity.
If this set is nonempty, the other positions of the tuple can be
redirected into it without affecting any product.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments

namespace Positions.Scalar

variable {n m : ℕ}

def oddSet (xs : Fin m → BitString n) : Pool n :=
  univ.filter fun x => Odd #{i | xs i = x}

theorem oddSet_subset (xs : Fin m → BitString n) : oddSet xs ⊆ univ.image xs := by
  intro x hx
  have hh := (mem_filter.mp hx).2
  obtain ⟨i,hi⟩ := card_pos.mp hh.pos
  exact mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩

theorem prod_oddSet (xs : Fin m → BitString n) (u : BooleanFunction n) :
    ∏ i, sign (u (xs i)) = ∏ x ∈ oddSet xs, sign (u x) := by
  rw [oddSet,prod_filter,← prod_fiberwise' univ xs (fun x => sign (u x))]
  apply prod_congr rfl
  intro x _
  rw [prod_const]
  split
  · rename_i hh
    obtain ⟨k,hk⟩ := hh
    rw [hk,pow_succ,pow_mul,show sign (u x)^2 = 1 from (sq _).trans (sign_self _)]
    simp
  rename_i hh
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hh
  rw [hk,← two_mul,pow_mul,show sign (u x)^2 = 1 from (sq _).trans (sign_self _)]
  simp

def productMoment (f : BooleanFunction n) (U : Pool n) :=
  ∑ a, ∏ x ∈ U, sign (f (shift a x))

theorem moment_oddSet (f : BooleanFunction n) (xs : Fin m → BitString n) :
    moment f xs = productMoment f (oddSet xs) :=
  sum_congr rfl fun a _ => prod_oddSet xs (f ∘ shift a)

theorem redirected (xs : Fin m → BitString n) {U : Pool n}
    (h : oddSet xs ⊆ U) (hu : U.Nonempty) :
    ∃ p : Fin m → Fin U.card, ∀ f : BooleanFunction n,
      moment f (enumerate U ∘ p) = moment f xs := by
  obtain ⟨y,hy⟩ := hu
  let e (x : BitString n) : U := if hx : x ∈ U then ⟨x,hx⟩ else ⟨y,hy⟩
  let p (i : Fin m) := U.equivFin (e (xs i))
  refine ⟨p,fun f => ?_⟩
  apply sum_congr rfl
  intro a _
  have hh (i : Fin m) : (enumerate U ∘ p) i = (e (xs i)).val := by simp [enumerate,p]
  simp only [hh]
  rw [prod_oddSet xs (fun x => f (shift a (e x).val)),prod_oddSet xs (fun x => f (shift a x))]
  exact prod_congr rfl fun x hx => by simp [e,h hx]

def distinct (U : Pool n) : Query n := ⟨U.card,enumerate U⟩

theorem distinct_expansion (U : Pool n) (t : ℕ) (f : BooleanFunction n) :
    value (distinct U) t f =
      ∑ p : Fin (2*t) → Fin U.card, moment f (enumerate U ∘ p) := by
  simp [value,response_contraction,distinct,sign,Function.comp_def]

end Positions.Scalar

end QGCT.Masking
