module

public import QGCT.Masking.ProbePatterns

/-!
# Normalized sign rows and concrete scalar probes

For each translation xor the row with its value at one anchor.
This removes the overall sign without changing any even product
or any even power of an unsigned correlation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity

namespace Positions.Stencil

variable {n d k t : ℕ} {f g : BooleanFunction n}

def normalized (z : Fin d → BitString n) (j : Fin d) (f : BooleanFunction n)
    (a : BitString n) (i : Fin d) := f (shift a (z j)) ^^ f (shift a (z i))

@[simp] theorem normalized_anchor (z : Fin d → BitString n) (j : Fin d)
    (f : BooleanFunction n) (a : BitString n) : normalized z j f a j = false := by
  simp [normalized]

theorem normalized_product (z : Fin d → BitString n) (j : Fin d) (f : BooleanFunction n)
    (p : Fin (2*k) → Fin d) :
    ∑ a, ∏ i, zs (normalized z j f a (p i)) = zmoment f (z ∘ p) := by
  simp [normalized,zs_xor,prod_mul_distrib,pow_mul,zmoment]

theorem recovered {z : Fin d → BitString n} {j : Fin d}
    (h : ¬ (discrepancies (normalized z j f) (normalized z j g)).Nonempty)
    (p : Fin (2*k) → Fin d) : moment f (z ∘ p) = moment g (z ∘ p) := by
  have he := difference_sum (normalized z j f) (normalized z j g)
    (fun r => ∏ i, zs (r (p i)))
  rw [normalized_product,normalized_product,not_nonempty_iff_eq_empty.mp h,sum_empty,
    sub_eq_zero] at he
  rw [← zmoment_cast,← zmoment_cast,he]

def query (z : Fin d → BitString n) (w : Fin d → Fin 5) : Scalar.Query n :=
  Scalar.expand z (fun i => (w i).val)

theorem query_length (z : Fin d → BitString n) (w : Fin d → Fin 5) :
    (query z w).1 ≤ 4*d := by
  rw [query,Scalar.expand_length]
  exact (sum_le_sum (g := fun _ => 4) (fun i _ => (show (w i).val ≤ 4 by omega))).trans
    (by simp [mul_comm])

theorem normalized_value (z : Fin d → BitString n) (j : Fin d) (f : BooleanFunction n)
    (w : Fin d → Fin 5) (t : ℕ) :
    Scalar.value (query z w) t f =
      ((∑ a, power t (dot (integer w) (normalized z j f a)) : ℤ) : ℝ) := by
  rw [query,Scalar.expand_value]
  simp only [Scalar.polynomial,Scalar.form,map_sum,map_mul,map_pow,MvPolynomial.eval_C,
    MvPolynomial.eval_X,one_mul,Int.cast_sum]
  apply sum_congr rfl
  intro a _
  have he : dot (integer w) (normalized z j f a) =
      zs (f (shift a (z j))) * ∑ i, zs (f (shift a (z i))) * (w i).val := by
    simp only [dot,integer,normalized,zs_xor,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [power,he,mul_pow,show zs (f (shift a (z j)))^(2*t) = 1 by rw [pow_mul,zs_sq,one_pow],
    one_mul]
  push_cast
  simp

theorem value_density (z : Fin d → BitString n) (j : Fin d) (ht : n+1 ≤ t)
    (h : (discrepancies (normalized z j f) (normalized z j g)).Nonempty) :
    Fintype.card (Fin d → Fin 5) ≤ 5^(n+2) *
      #{w : Fin d → Fin 5 | Scalar.value (query z w) t f ≠ Scalar.value (query z w) t g} := by
  have hi : 2*Fintype.card (BitString n) ≤ 2^(n+1) := by simp [BitString,pow_succ']
  have he := pattern_density hi j (normalized_anchor z j f) (normalized_anchor z j g) h ht
  apply he.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  rw [mem_filter,normalized_value z j f,normalized_value z j g]
  exact ⟨mem_univ _,fun h => (mem_filter.mp hw).2 (Int.cast_injective h)⟩

end Positions.Stencil

end QGCT.Masking
