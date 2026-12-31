module

public import QGCT.Masking.QueryProjectiveCost

/-!
# A residual ambiguity at every even power

Nonzero linear forms can have different kernels. Every normalized
moment at an even power coincides, so every measurement of an even
number of translated copies also coincides, with no query limit.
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

theorem LinearPhase.product (h : LinearPhase f) (xs : Fin d → BitString n) :
    moment f xs = (∑ a, sign (f a)^d) * ∏ i, sign (f (xs i)) := by
  simp only [moment,h _ _,Tagged.sign_xor,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,sum_mul]

theorem LinearPhase.sum_zero (h : LinearPhase f) (hx : f x = true) :
    ∑ a, sign (f a) = 0 := by
  have hh : ∑ a, sign (f a) = ∑ a, -sign (f a) := by
    rw [← Equiv.sum_comp (Rigidity.translate x) (fun a => sign (f a))]
    simp only [Rigidity.translate_apply,h _ _,Tagged.sign_xor,hx]
    simp only [show sign true = -1 by simp [sign],neg_one_mul]
  rw [sum_neg_distrib] at hh
  linarith

theorem LinearPhase.power (hf : LinearPhase f) (hx : f x = true) (hc : Even c)
    (xs : Fin d → BitString n) :
    moment f xs ^ c = (if Even d then (2:ℝ)^n else 0)^c := by
  rw [hf.product]
  by_cases he : Even d
  · rw [ite_eq_left he]
    obtain ⟨d,rfl⟩ := he
    obtain ⟨c,rfl⟩ := hc
    simp only [← two_mul,pow_mul,Mixed.sign_sq,one_pow,sum_const,card_univ,rows,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one,mul_pow,← prod_pow,prod_const_one]
  have ho := Nat.not_even_iff_odd.mp he
  simp only [ite_eq_right he,sign_odd ho,hf.sum_zero hx,zero_mul]

theorem LinearPhase.blind (hf : LinearPhase f) (hx : f x = true)
    (hg : LinearPhase g) (hy : g y = true) (hc : Even c) (t : ℕ) :
    Free.Agrees f g c t 0 := by
  intro E
  have hu : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n, moment g xs ^ c = moment f xs ^ c :=
    fun _ _ xs => (hg.power hy hc xs).trans (hf.power hx hc xs).symm
  rw [Dense.distance,Cycles.observed_eq E hu,sub_self,abs_zero,zero_div]

theorem distinct_kernels (hc : Even c) :
    ∃ (P : Chart 2 1) (f g : BooleanFunction 2), P.Fixed f ∧ ¬ P.Fixed g ∧
      (∀ d, Near f g c d 0) ∧ ∀ t, Free.Agrees f g c t 0 := by
  obtain ⟨P,hP⟩ := front_chart 1 1
  let f : BooleanFunction 2 := fun x => x 0
  let g : BooleanFunction 2 := fun x => x 1
  have hf : LinearPhase f := fun _ _ => Bool.xor_comm ..
  have hg : LinearPhase g := fun _ _ => Bool.xor_comm ..
  have hx : f ![true,false] = true := rfl
  have hy : g ![false,true] = true := rfl
  refine ⟨P,f,g,?_,?_,?_,hf.blind hx hg hy hc⟩
  · intro x y he
    rw [hP] at he
    exact congrFun he 0
  · intro hu
    have hh := hu ![false,false] ![false,true] (by rw [hP]; funext i; fin_cases i; rfl)
    exact Bool.false_ne_true hh
  intro d xs
  rw [discrepancy,hf.power hx hc,hg.power hy hc,sub_self,abs_zero,zero_div]

end Coherent.Quotients

end QGCT.Masking
