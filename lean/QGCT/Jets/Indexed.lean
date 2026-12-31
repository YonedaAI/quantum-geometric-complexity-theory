module

public import QGCT.Jets.Eliminate
public import QGCT.Jets.Correlations

/-!
# Polynomially time-dependent recurrences

Coefficients are multivariate polynomials in the indexed future
values of the sequence. The outer polynomial variable is time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

def Indexed (u : ℕ → ℝ) := ∃ q : Index.Rule, q ≠ 0 ∧ Index.Holds q u

variable {u : ℕ → ℝ}

namespace Index

open Polynomial

theorem remove_time {x : ℕ → ℕ → ℝ} (a : Action) (hx : Follows a x)
    (q : Rule) (hq : q ≠ 0) (h : Relation q x) :
    ∃ p : Coef, p ≠ 0 ∧ ∀ᶠ n in atTop, MvPolynomial.eval (x n) p = 0 := by
  induction heq : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind d ih =>
    by_cases hd : q.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hd] at h hq
      refine ⟨_,fun he => hq ((congrArg C he).trans C_0),?_⟩
      filter_upwards [h] with n hn
      simpa only [test,Polynomial.map_C,eval_C] using hn
    obtain ⟨b,hb,v,hv,hc⟩ := periodic (leadingCoeff_ne_zero.mpr hq)
    exact ih _ ((reduce_degree a hq hd b).trans_eq heq)
      (eliminate a q b) (survives a hb hd hv hc) (h.eliminate_rule a hx b) rfl

theorem reduce (q : Rule) (hq : q ≠ 0) (h : Holds q u) : Recurrence u :=
  remove_time standard (basic u) q hq h

end Index

theorem indexed_iff : Indexed u ↔ Recurrence u := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact Index.reduce q hq h
  rintro ⟨p,hp,h⟩
  refine ⟨Polynomial.C p,fun he => hp (Polynomial.C_injective
    (he.trans Polynomial.C_0.symm)),?_⟩
  filter_upwards [h] with n hn
  simpa only [Index.atTime,Polynomial.map_C,Polynomial.eval_C] using hn

end QGCT.Jets

open Cslib Cslib.Complexity Turing.MultiTapeTM
open QGCT.Jets QGCT.Uniform

namespace QGCT.Comparison

theorem cycle_indexed (C : Cycle) {i : ℕ} (hi : Decides i C.verifier.language) :
    (P encBits = NP encBits ↔ Jets.Linear (correlation false i)) ∧
    (P encBits ≠ NP encBits ↔ ¬Jets.Indexed (correlation false i)) := by
  rw [indexed_iff]
  exact cycle_recurrence C hi

end QGCT.Comparison
