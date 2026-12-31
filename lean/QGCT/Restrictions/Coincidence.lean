module

public import QGCT.Restrictions.Variance

/-!
# Expressing simultaneous matches through three two-point correlations
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

def agrees (f : BooleanFunction n) (g : BooleanFunction r) (a : Tape n r)
    (z : BitString r) := f (X a z) = g z

def chance (f : BooleanFunction n) (g : BooleanFunction r) (a : Tape n r) :=
  (cube r).prob (agrees f g a)

def pair (f h : BooleanFunction n) (g u : BooleanFunction r) (a : Tape n r) :=
  (cube r).prob fun z => agrees f g a z ∧ agrees h u a z

theorem bit_match (a b : Bool) :
    2 * (if a = b then (1:ℝ) else 0) = 1 + sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem bits_match (a b c d : Bool) :
    4 * (if a = b ∧ c = d then (1:ℝ) else 0) =
      1 + sign a * sign b + sign c * sign d + sign (a ^^ c) * sign (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [sign]

theorem chance_corr (f : BooleanFunction n) (g : BooleanFunction r) (a : Tape n r) :
    2 * chance f g a = 1 + corr f g a := by
  rw [chance,Law.prob,← Law.scale,corr,← (cube r).const 1,← Law.add]
  apply mean_congr
  intro z
  have hh := bit_match (f (X a z)) (g z)
  by_cases h : f (X a z) = g z <;> simpa [agrees,h] using hh

theorem pair_corr (f h : BooleanFunction n) (g u : BooleanFunction r) (a : Tape n r) :
    4 * pair f h g u a =
      1 + corr f g a + corr h u a + corr (plus f h) (plus g u) a := by
  rw [pair,Law.prob,← Law.scale,corr,corr,corr,← (cube r).const 1,
    ← Law.add,← Law.add,← Law.add]
  apply mean_congr
  intro z
  have hh := bits_match (f (X a z)) (g z) (h (X a z)) (u z)
  by_cases e : f (X a z) = g z <;> by_cases e' : h (X a z) = u z <;>
    simpa [agrees,plus,e,e'] using hh

theorem unit_prob {α : Type*} [Fintype α] (μ : Law α) (P : α → Prop) :
    μ.prob P ≤ 1 := μ.le_const (by intro; split <;> norm_num)

theorem all_copies {α : Type*} [Fintype α] (μ : Law α) (P : α → Prop) (k : ℕ) :
    (Law.independent (fun _ : Fin k => μ)).prob (fun z => ∀ i, P (z i)) = μ.prob P ^ k := by
  rw [Law.all _ (fun _ => P),prod_const,card_univ,Fintype.card_fin]

end QGCT.Restrictions
