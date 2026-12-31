module

public import QGCT.Masking.QueryTaggedLower

/-!
# Sampled phase states with a distinguished bit

For each sampled tuple we use two branches, differing only in whether
they include the anchor. Opposite anchor bits give orthogonal states.
With equal anchor bits the inner product is an empirical correlation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Noise
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples mask mask_size mask_char)
open Fingerprint (normal normal_sq state reaches)

variable {n k : ℕ} {J : Type} [Fintype J]

def anchor (n : ℕ) := push false (push false (origin n))

def address (x : BitString n) := push false (push true x)

def read (f : BooleanFunction (n+2)) : BooleanFunction n := fun x => f (address x)

def masks (z : J → Tuples n k) (j : Bool × J) : Finset (BitString (n+2)) :=
  let y : Tuples (n+2) k := address ∘ z j.2
  if j.1 then mask (Fin.cons (anchor n) y) else mask y

omit [Fintype J] in
theorem length (z : J → Tuples n k) (j) : #(masks z j) ≤ k+1 := by
  unfold masks
  dsimp only
  split
  · exact mask_size _
  exact (mask_size _).trans (Nat.le_succ k)

abbrev Carrier (n : ℕ) (J : Type) [Fintype J] := Space (n+2) (Bool × (Bool × J))

def finger (z : J → Tuples n k) (b : Bool) (v : BooleanFunction n) : Carrier n J :=
  pack fun j : Bool × J => (normal (Bool × J):ℂ) •
    (((if j.1 then sign b else 1) * ∏ i, sign (v (z j.2 i)):ℝ):ℂ) • Fingerprint.rest (n+2)

theorem state_eq (z : J → Tuples n k) (f : BooleanFunction (n+2)) :
    state (masks z) f = finger z (f (anchor n)) (read f) := by
  unfold state finger
  apply congrArg pack
  funext j
  unfold masks
  dsimp only
  split <;> simp only [mask_char,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    *,one_mul,Function.comp_apply,read]

def corr (f g : BooleanFunction n) (xs : Tuples n k) :=
  ∏ i, sign (f (xs i)) * sign (g (xs i))

def mean (z : J → Tuples n k) (f g : BooleanFunction n) :=
  (∑ j, corr f g (z j))/(Fintype.card J:ℝ)

theorem finger_inner [Nonempty J] (z : J → Tuples n k) (f g : BooleanFunction n) (b : Bool) :
    inner ℂ (finger z false f) (finger z b g) = ((if b then 0 else mean z f g:ℝ):ℂ) := by
  let w := normal (Bool × J)
  have hh : (∑ j : Bool × J, w^2 * ((if j.1 then sign b else 1) * corr f g (z j.2))) =
      if b then 0 else mean z f g := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have hw : 2*(Fintype.card J:ℝ)*w^2 = 1 := by
      simpa [w] using normal_sq (Bool × J)
    cases b
    · simp [sign,← mul_sum,mean]
      rw [eq_div_iff (by positivity)]
      linear_combination (∑ j, corr f g (z j)) * hw
    simp [sign]
  rw [← hh,Complex.ofReal_sum,finger,finger,pack_inner]
  apply sum_congr rfl
  intro j _
  simp only [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,Fingerprint.rest_norm,
    map_mul,Complex.conj_ofReal,corr,prod_mul_distrib,show sign false = 1 from rfl,ite_self,w,
    Complex.ofReal_mul,Complex.ofReal_pow]
  push_cast
  ring

theorem unit [Nonempty J] (z : J → Tuples n k) (f : BooleanFunction n) :
    ‖finger z false f‖ = 1 := by
  let h := fun x : BitString (n+2) => if rest x 0 then f (rest (rest x)) else false
  have he := (reaches (masks z) (length z)).norm h
  rw [state_eq] at he
  have hr : read h = f := by funext x;simp [h,read,address]
  rw [hr] at he
  simpa [h,anchor] using he

theorem sign_flip (z : J → Tuples n k) (v : BooleanFunction n) (b : Bool) :
    finger z false (fun x => b ^^ v x) = ((sign b:ℂ)^k) • finger z false v := by
  apply PiLp.ext
  intro i
  simp only [finger,pack,WithLp.ofLp_toLp,PiLp.smul_apply,sign_xor,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,Complex.ofReal_mul,Complex.ofReal_pow,smul_eq_mul]
  ring

theorem prob_flip (A : Module.End ℂ (Carrier n J)) (z : J → Tuples n k)
    (v : BooleanFunction n) (b : Bool) :
    prob A (finger z false (fun x => b ^^ v x)) = prob A (finger z false v) := by
  rw [sign_flip,prob,prob,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
      map_pow,Complex.conj_ofReal,← mul_pow,← Complex.ofReal_mul,← sq,Mixed.sign_sq]
  simp

end Coherent.Tagged

end QGCT.Masking
