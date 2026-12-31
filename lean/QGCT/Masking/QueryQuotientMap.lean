module

public import QGCT.Masking.QueryJointProfiles

/-!
# Comparing normalized moments through binary linear quotients

A split surjection specifies the quotient of the Boolean cube. There is
no requirement that the relevant linear coordinates be input wires.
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

structure Chart (n m : ℕ) where
  drop : BitString n → BitString m
  lift : BitString m → BitString n
  down : ∀ x y, drop (shift x y) = shift (drop x) (drop y)
  up : ∀ x y, lift (shift x y) = shift (lift x) (lift y)
  section_id : ∀ x, drop (lift x) = x

def Chart.Fixed (P : Chart n m) (f : BooleanFunction n) :=
  ∀ x y, P.drop x = P.drop y → f x = f y

variable {P : Chart n m}

theorem Chart.Fixed.rep (h : P.Fixed f) : (f ∘ P.lift) ∘ P.drop = f :=
  funext fun _ => h _ _ (P.section_id _)

theorem Chart.Fixed.diff (h : P.Fixed f) (a : BitString n) : P.Fixed (diff f a) := by
  intro x y he
  have ha := h (shift a x) (shift a y) (by rw [P.down,P.down,he])
  simp only [Noise.diff,combine,translates,h x y he,ha]

theorem Chart.average (P : Chart n m) (F : BitString m → ℝ) :
    (∑ x, F (P.drop x)) / 2^n = (∑ y, F y) / 2^m := by
  have ha (y : BitString m) :
      ∑ x, F (shift (P.drop x) y) = ∑ x, F (P.drop x) := by
    apply Fintype.sum_equiv (Rigidity.translate (P.lift y))
    intro x
    rw [Rigidity.translate_apply,P.down,P.section_id,shift_comm]
  have hb (x : BitString n) :
      ∑ y, F (shift (P.drop x) y) = ∑ y, F y :=
    Fintype.sum_equiv (Rigidity.translate (P.drop x)) _ _ (fun _ => rfl)
  have hc := sum_congr (s₁ := univ) rfl fun y _ => ha y
  rw [sum_comm] at hc
  simp only [hb,sum_const,card_univ,rows,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ ((2:ℝ)^n)]
  exact hc.symm

def normalized (f : BooleanFunction n) (xs : Fin d → BitString n) := moment f xs / 2^n

def Near (f g : BooleanFunction n) (c d : ℕ) (ε : ℝ) :=
  ∀ xs : Fin d → BitString n, |normalized f xs ^ c - normalized g xs ^ c| ≤ ε

theorem discrepancy (f g : BooleanFunction n) (c : ℕ) (xs : Fin d → BitString n) :
    |normalized f xs ^ c - normalized g xs ^ c| =
      |moment f xs ^ c - moment g xs ^ c| / (2^n)^c := by
  rw [normalized,normalized,div_pow,div_pow,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<(2^n)^c)]

theorem near_iff : Near f g c d ε ↔ Cycles.Close f g c d (ε*(2^n)^c) := by
  simp only [Near,discrepancy,Cycles.Close,div_le_iff₀ (by positivity : (0:ℝ)<(2^n)^c)]

theorem Near.symm (h : Near f g c d ε) : Near g f c d ε := near_iff.mpr (near_iff.mp h).symm

theorem Near.lower (h : Near f g c (2*t) ε) (hk : k ≤ t) : Near f g c (2*k) ε :=
  near_iff.mpr ((near_iff.mp h).lower hk)

theorem Chart.pull (P : Chart n m) (u : BooleanFunction m) (xs : Fin d → BitString n) :
    normalized (u ∘ P.drop) xs = normalized u (P.drop ∘ xs) := by
  simpa only [normalized,moment,Function.comp_apply,P.down] using
    P.average (fun a => ∏ i, sign (u (shift a (P.drop (xs i)))))

theorem Chart.near_iff (P : Chart n m) :
    Near (u ∘ P.drop) (v ∘ P.drop) c d ε ↔ Near u v c d ε := by
  constructor
  · intro h xs
    have hu : P.drop ∘ (P.lift ∘ xs) = xs := funext fun _ => P.section_id _
    simpa only [P.pull,hu] using h (P.lift ∘ xs)
  intro h xs
  rw [P.pull,P.pull]
  exact h _

theorem Near.descend (h : Near f g c d ε) (hf : P.Fixed f) (hg : P.Fixed g) :
    Near (f ∘ P.lift) (g ∘ P.lift) c d ε := by
  rw [← P.near_iff,hf.rep,hg.rep]
  exact h

end Coherent.Quotients

end QGCT.Masking
