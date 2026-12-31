module

public import QGCT.Spans.Doubling

/-!
# Uniform probability and index of a represented pattern
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

theorem mass (C : Code n) (R : Finset (BitString n)) (a : Word R)
    (ha : a ∈ catalog C R) :
    (draw C).prob (fun u => snap R u.val = a) ≤ 1 / (count C R:ℝ) := by
  obtain ⟨v,hv,rfl⟩ := represented.mp ha
  let P (z : Word R) (u : C.words) := snap R u.val = z
  have hh (z : Word R) (hz : z ∈ catalog C R) :
      (draw C).prob (P (snap R v)) ≤ (draw C).prob (P z) := by
    obtain ⟨w,hw,rfl⟩ := represented.mp hz
    simp only [P,snap_eq]
    exact same_match C R ⟨v,hv⟩ ⟨w,hw⟩
  have ht := (draw C).separate (catalog C R) P (f := fun _ => 1) (v := fun _ => 1)
    (fun _ => le_rfl.trans (by norm_num)) (fun i _ j _ x hi hj => hi.symm.trans hj)
    (fun _ _ _ _ => le_rfl)
  simp only [one_mul,Law.const] at ht
  have hp := (sum_le_sum hh).trans ht
  rw [sum_const,nsmul_eq_mul,mul_comm] at hp
  exact (le_div_iff₀ (show 0 < (count C R:ℝ) by exact_mod_cast positive C R)).mpr hp

theorem represented_mass (C D : Code n) (R : Finset (BitString n)) :
    (draw C).prob (fun u => D.Fits R u.val) ≤ (count D R:ℝ) / count C R := by
  let P (a : Word R) (u : C.words) := snap R u.val = a
  have hh (u : C.words) : D.Fits R u.val → ∃ a ∈ catalog D R, P a u :=
    fun hu => ⟨_,realized.mpr hu,rfl⟩
  refine ((draw C).pr_le hh).trans (((draw C).union _ P).trans ?_)
  have he (a : Word R) (_ : a ∈ catalog D R) : (draw C).prob (P a) ≤ 1 / (count C R:ℝ) := by
    by_cases ha : a ∈ catalog C R
    · exact mass C R a ha
    have hn (u : C.words) : ¬ P a u :=
      fun h => ha (represented.mpr ⟨_,u.property,h⟩)
    simp only [Law.prob,hn,↓reduceIte,Law.const]
    positivity
  refine (sum_le_sum he).trans ?_
  simp [count,div_eq_mul_inv]

end QGCT.Spans
