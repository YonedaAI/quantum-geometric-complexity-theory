module

public import QGCT.Masking.QuerySignalSplit

/-!
# An exact autocorrelation identity for a rarely selected branch
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

open Tagged (sign_xor)

theorem sum_blocks {R : Type} [AddCommMonoid R] (F : BitString (n+m) → R) :
    ∑ a, F a = ∑ y : BitString m, ∑ x : BitString n, F (Fin.append x y) := by
  rw [← Equiv.sum_comp (parts n m).symm,Fintype.sum_prod_type,sum_comm]
  rfl

def condition (n : ℕ) (a : BitString (n+(p+1))) (y : BitString p) :=
  shift y (rest (back n (p+1) a)) = origin p

theorem branch_sign (f g : BooleanFunction n) (a : BitString (n+(p+1)))
    (x : BitString n) (z : Bool) (y : BitString p) :
    sign (branch f g p (shift (Fin.append x (push z y)) a)) =
      if condition n a y then
        sign (back n (p+1) a 0) * sign z * sign (f (shift x (front n (p+1) a)))
      else sign (g (shift x (front n (p+1) a))) := by
  have h₁ : front n (p+1) (shift (Fin.append x (push z y)) a) =
      shift x (front n (p+1) a) := by
    change shift (front n (p+1) (Fin.append x (push z y))) _ = _
    rw [front_append];rfl
  have h₂ : back n (p+1) (shift (Fin.append x (push z y)) a) =
      shift (push z y) (back n (p+1) a) := by
    change shift (back n (p+1) (Fin.append x (push z y))) _ = _
    rw [back_append];rfl
  unfold branch condition
  rw [h₁,h₂,Noise.rest_shift,Noise.rest_push]
  split
  · rw [sign_xor,show shift (push z y) (back n (p+1) a) 0 = (back n (p+1) a 0 ^^ z) from rfl,
      sign_xor,mul_comm]
  rfl

theorem sum_tags {R : Type} [AddCommMonoid R] (F : BitString (n+(p+1)) → R) :
    ∑ a, F a = ∑ y : BitString p, ∑ b, ∑ x : BitString n, F (Fin.append x (push b y)) := by
  rw [sum_blocks,Tagged.sum_push,sum_comm]

theorem pair_sum (h : EvenAgreement f g 1) (a b : BitString n) :
    ∑ x, sign (f (shift x a)) * sign (f (shift x b)) =
      ∑ x, sign (g (shift x a)) * sign (g (shift x b)) := by
  simpa [moment,Fin.prod_univ_two] using h ![a,b]

theorem branch_pair (h : EvenAgreement f g 1) (p : ℕ)
    (xs : Fin 2 → BitString (n+(p+1))) :
    moment (branch f g p) xs = moment (branch g g p) xs := by
  simp only [moment,Fin.prod_univ_two]
  rw [sum_tags (n := n) (p := p),sum_tags (n := n) (p := p)]
  apply sum_congr rfl
  intro y _
  simp only [branch_sign]
  have ht : sign true = -1 := by simp [sign]
  have hf : sign false = 1 := by simp [sign]
  by_cases h₀ : condition n (xs 0) y <;> by_cases h₁ : condition n (xs 1) y
  · simp only [h₀,h₁,ite_true]
    apply sum_congr rfl
    intro b _
    simp only [mul_mul_mul_comm (sign _ * sign b) (sign _) (sign _ * sign b),
      ← mul_sum]
    rw [pair_sum h]
  · simp [h₀,h₁,ht,hf]
  · simp [h₀,h₁,ht,hf]
  simp [h₀,h₁]

end Coherent.Quotients.Fusion

end QGCT.Masking
