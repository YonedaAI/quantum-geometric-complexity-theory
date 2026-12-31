module

public import QGCT.Masking.NoisePenalty

/-!
# Translating a nontrivial sign to generate the constant negative sign

A finite product of translates that has the largest possible period
group among nonidentity products must be constant. If a displacement
breaks it, multiply by that translate. The old periods persist, the
new displacement becomes a period, and the product is nonidentity.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n m : ℕ} {s : BitString n → ℤ}

def periods (s : BitString n → ℤ) :=
  univ.filter fun v => ∀ x, s (shift v x) = s x

@[simp] theorem mem_periods {v : BitString n} : v ∈ periods s ↔ ∀ x, s (shift v x) = s x :=
  by simp [periods]

def derivative (s : BitString n → ℤ) (v : BitString n) (x : BitString n) :=
  s x * s (shift v x)

theorem periods_derivative (s : BitString n → ℤ) (v : BitString n) :
    periods s ⊆ periods (derivative s v) := by
  intro u hu
  apply mem_periods.mpr
  intro x
  have he : shift v (shift u x) = shift u (shift v x) := by
    rw [shift_assoc,shift_assoc,shift_comm v u]
  rw [derivative,derivative,he,mem_periods.mp hu,mem_periods.mp hu]

theorem periods_grow {v : BitString n} (hv : v ∉ periods s) :
    #(periods s) < #(periods (derivative s v)) := by
  apply card_lt_card
  refine ⟨periods_derivative s v,fun hh => hv (hh (mem_periods.mpr fun x => ?_))⟩
  rw [derivative,shift_twice,derivative,mul_comm]

theorem derivative_ne {v : BitString n} (hv : v ∉ periods s) (hs : ∀ x, s x*s x = 1) :
    ∃ x, derivative s v x ≠ 1 := by
  by_contra! h
  apply hv
  apply mem_periods.mpr
  intro x
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hs x)) ((h x).trans (hs x).symm)

theorem experiment_derivative (s : BitString n → ℤ) (xs : Fin m → BitString n)
    (v : BitString n) :
    experiment s (Fin.append xs (fun i => shift v (xs i))) = derivative (experiment s xs) v := by
  funext a
  have he (x) : shift a (shift v x) = shift (shift v a) x := by
    rw [shift_assoc,shift_comm a v]
  rw [experiment,Fin.prod_univ_add]
  simp only [experiment,derivative,Fin.append_left,Fin.append_right,he]

theorem experiment_sq (hs : ∀ x, s x * s x = 1) (xs : Fin m → BitString n)
    (a : BitString n) : experiment s xs a * experiment s xs a = 1 := by
  simp [experiment,← prod_mul_distrib,hs]

theorem generate (hs : ∀ x, s x * s x = 1) (hn : ∃ x, s x ≠ 1) :
    ∃ m, ∃ xs : Fin m → BitString n, ∀ a, experiment s xs a = -1 := by
  classical
  let U := univ.filter fun P : Finset (BitString n) =>
    ∃ m, ∃ xs : Fin m → BitString n, P = periods (experiment s xs) ∧
      ∃ a, experiment s xs a ≠ 1
  have hu : periods s ∈ U := by
    have he : experiment s ![origin n] = s := by
      funext a
      simp [experiment]
    exact mem_filter.mpr ⟨mem_univ _,1,![origin n],by rw [he];exact ⟨rfl,hn⟩⟩
  obtain ⟨P,hP,hm⟩ := exists_max_image U card ⟨_,hu⟩
  obtain ⟨_,m,xs,rfl,a,ha⟩ := mem_filter.mp hP
  have hneg : experiment s xs a = -1 :=
    (sq_eq_one_iff.mp (by rw [sq,experiment_sq hs])).resolve_left ha
  have hp (v : BitString n) : v ∈ periods (experiment s xs) := by
    by_contra hv
    apply (periods_grow hv).not_ge
    apply hm
    refine mem_filter.mpr ⟨mem_univ _,m+m,Fin.append xs (fun i => shift v (xs i)),?_⟩
    rw [experiment_derivative]
    exact ⟨rfl,derivative_ne hv (experiment_sq hs xs)⟩
  refine ⟨m,xs,fun y => ?_⟩
  have hh := mem_periods.mp (hp (shift y a)) a
  rw [← shift_assoc,shift_self,shift_right_zero,hneg] at hh
  exact hh

end Noise

end QGCT.Masking
