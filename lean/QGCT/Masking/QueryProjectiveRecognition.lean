module

public import QGCT.Masking.QueryProjective

/-!
# Exact recovery of the quotient tests from noisy powered moments

At odd powers the linear sign is recovered as well. The precision
assumption includes the factor two loss in normalized variation or
acceptance comparisons.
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

theorem Allows.small (h : Allows n ε) : ε < 2 := by
  by_contra! he
  rcases h with h|⟨hn,h⟩
  · exact h.not_ge (he.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))))
  have hu : (2:ℝ)^2 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  exact h.not_ge ((show (4:ℝ) ≤ 2 * 2^2 by norm_num).trans
    (mul_le_mul he hu (by norm_num) (by positivity)))

theorem Near.rigid (h : Near f g (c+1) (2*t) ε) (ht : 0 < t)
    (he : Allows n ε) (hg : RigidPair g x y) : RigidPair f x y := by
  have hh : Near f g (c+1) 2 ε := h.lower (k := 1) ht
  apply rigid_iff.mpr
  exact he.elim (fun h => hh.extreme h hg.maximal)
    (fun h => hh.extreme_even (d := 1) h.1 h.2 hg.maximal)

theorem Near.projective (h : Near f g (c+1) (2*t) ε) (ht : 0 < t)
    (he : Allows n ε) : P.Projective f ↔ P.Projective g :=
  ⟨fun hh x y hu => h.symm.rigid ht he (hh x y hu),
    fun hh x y hu => h.rigid ht he (hh x y hu)⟩

theorem RigidPair.normalized (h : RigidPair f x y) :
    Quotients.normalized f ![x,y] = sign (f x ^^ f y) := by
  rw [Quotients.normalized,h.value,mul_div_cancel_left₀ _ (by positivity)]

theorem sign_odd (ho : Odd c) (a : Bool) : sign a ^ c = sign a := by
  cases a
  · simp [sign]
  simp [sign,ho.neg_one_pow]

theorem Near.rigid_value (h : Near f g (c+1) (2*t) ε) (ht : 0 < t)
    (he : Allows n ε) (ho : Odd (c+1)) (hg : RigidPair g x y) :
    (f x ^^ f y) = (g x ^^ g y) := by
  have hh : Near f g (c+1) 2 ε := h.lower (k := 1) ht
  have hv := (hh ![x,y]).trans_lt he.small
  rw [(h.rigid ht he hg).normalized,hg.normalized,sign_odd ho,sign_odd ho] at hv
  generalize (f x ^^ f y) = a at *
  generalize (g x ^^ g y) = b at *
  cases a <;> cases b <;> norm_num [sign] at *

theorem Near.fixed_odd (h : Near f g (c+1) (2*t) ε) (ht : 0 < t)
    (he : Allows n ε) (ho : Odd (c+1)) (hg : P.Fixed g) : P.Fixed f := by
  intro x y hu
  have hh := h.rigid_value ht he ho (hg.projective x y hu)
  rw [hg x y hu,Bool.xor_self] at hh
  exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ hh

theorem Chart.Projective.diff (hp : P.Projective f) (z : BitString n) :
    P.Fixed (Noise.diff f z) := by
  intro x y hu
  exact (show ∀ a b c d : Bool, (c ^^ d) = (a ^^ b) → (a ^^ c) = (b ^^ d)
    by decide) _ _ _ _ (hp x y hu z)

end Coherent.Quotients

end QGCT.Masking
