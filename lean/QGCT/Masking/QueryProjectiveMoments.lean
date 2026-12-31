module

public import QGCT.Masking.QueryProjectiveTree

/-!
# Exact phase transport of the even-order moment tensors

For any split quotient the canonical phase vanishes on its section.
Consequently even-order data descend directly along that section, and
a power of even parity removes the phase at every ambient tuple.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}


variable {P : Chart n m} {x y z : BitString n}

theorem Chart.phase_section (P : Chart n m) (f : BooleanFunction n) (x : BitString m) :
    P.phase f (P.lift x) = false := by simp [phase,P.section_id]

theorem Chart.Projective.sign (h : P.Projective f) (x y : BitString n) :
    Masking.sign (f (shift x y)) = Masking.sign (P.phase f x) * Masking.sign (P.phase f y) *
      Masking.sign ((f ∘ P.lift) (shift (P.drop x) (P.drop y))) := by
  have hu := congrFun (P.phase_rep f) (shift x y)
  simp only [combine,Function.comp_apply,h.phase_linear _ _,P.down] at hu
  rw [← hu,Tagged.sign_xor,Tagged.sign_xor]
  rfl

theorem Chart.Projective.transport (h : P.Projective f) (xs : Fin (2*d) → BitString n) :
    normalized f xs = (∏ i, Masking.sign (P.phase f (xs i))) *
      normalized (f ∘ P.lift) (P.drop ∘ xs) := by
  rw [← P.pull,normalized,normalized,← mul_div_assoc,moment,moment,mul_sum]
  apply congrArg (· / ((2:ℝ)^n))
  apply sum_congr rfl
  intro a _
  simp only [h.sign _ _,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    pow_mul,Mixed.sign_sq,one_pow,one_mul,Function.comp_apply,P.down]

theorem Chart.Projective.section (h : P.Projective f) (xs : Fin (2*d) → BitString m) :
    normalized f (P.lift ∘ xs) = normalized (f ∘ P.lift) xs := by
  have hu : P.drop ∘ (P.lift ∘ xs) = xs := funext fun _ => P.section_id _
  rw [h.transport,hu]
  simp [P.phase_section,Masking.sign]

theorem Near.phase_descend (h : Near f g c (2*d) ε)
    (hf : P.Projective f) (hg : P.Projective g) :
    Near (f ∘ P.lift) (g ∘ P.lift) c (2*d) ε := by
  intro xs
  rw [← hf.section,← hg.section]
  exact h _

theorem Chart.Projective.even_power (h : P.Projective f) (hc : Even c)
    (xs : Fin (2*d) → BitString n) :
    normalized f xs ^ c = normalized (f ∘ P.lift) (P.drop ∘ xs) ^ c := by
  obtain ⟨j,rfl⟩ := hc
  rw [h.transport,mul_pow]
  simp only [← two_mul,pow_mul,← prod_pow,Mixed.sign_sq,prod_const_one,one_pow,one_mul]

theorem phase_near_iff (hc : Even c) (hf : P.Projective f) (hg : P.Projective g) :
    Near f g c (2*d) ε ↔ Near (f ∘ P.lift) (g ∘ P.lift) c (2*d) ε := by
  refine ⟨fun h => h.phase_descend hf hg,?_⟩
  intro h xs
  rw [hf.even_power hc,hg.even_power hc]
  exact h _

end Coherent.Quotients

end QGCT.Masking
