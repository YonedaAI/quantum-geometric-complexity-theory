module

public import QGCT.Masking.QueryClassicalDeterministic

/-!
# Controlling complex statistics by adaptive transcript variation

For each signed family, one adaptive policy witnesses an upper bound
on a weighted response. A decision on the first query combines the
two optimal continuations without any loss in the bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.ClassicalPath

open Cycles (Policy)

variable {n d : ℕ} {B : ℝ}

def branch (x : BitString n) (P : Bool → Policy n d) : Policy n (d+1) where
  addr y := Fin.cons x ((P (y 0)).addr (Fin.tail y))
  past i y z h := by
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Fin.cons_succ,Fin.cons_succ,h 0 (Fin.succ_pos i)]
      apply Policy.past
      exact fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj)

theorem consistent_branch (x : BitString n) (P : Bool → Policy n d)
    (u : BooleanFunction n) (b : Bool) (y : BitString d) :
    (branch x P).consistent u (Fin.cons b y) ↔ u x = b ∧ (P b).consistent u y := by
  constructor
  · intro h
    exact ⟨by simpa [branch] using h 0,fun i => by simpa [branch] using h i.succ⟩
  rintro ⟨h,hh⟩ i
  cases i using Fin.cases with
  | zero => simpa [branch] using h
  | succ i => simpa [branch] using hh i

variable {J : Type} [Fintype J] (R : J → BooleanFunction n) (w : J → ℝ)

def restrict (x : BitString n) (b : Bool) (j : J) := if R j x = b then w j else 0

def variation (P : Policy n d) :=
  ∑ y, |∑ j, if P.consistent (R j) y then w j else 0|

theorem variation_nonneg (P : Policy n d) : 0 ≤ variation R w P :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem variation_branch (x : BitString n) (P : Bool → Policy n d) :
    variation R w (branch x P) = ∑ b, variation R (restrict R w x b) (P b) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => Bool)
  unfold variation
  rw [← Equiv.sum_comp e _,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  congr 1
  apply sum_congr rfl
  intro j _
  change (if (branch x P).consistent (R j) (Fin.cons b y) then w j else 0) = _
  simp only [consistent_branch,restrict]
  split_ifs <;> simp_all

def response (F : BooleanFunction n → ℂ) := ∑ j, (w j:ℂ) * F (R j)

theorem response_branch (x : BitString n) (F : Bool → BooleanFunction n → ℂ) :
    response R w (fun u => F (u x) u) = ∑ b, response R (restrict R w x b) (F b) := by
  unfold response
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (R j x) (mem_univ _)]
  · simp [restrict]
  intro b _ hb
  simp [restrict,Ne.symm hb]

def PathBound (d : ℕ) (B : ℝ) (F : BooleanFunction n → ℂ) :=
  ∀ (J : Type) [Fintype J] (R : J → BooleanFunction n) (w : J → ℝ),
    ∃ P : Policy n d, ‖response R w F‖ ≤ B * variation R w P

variable {F : BooleanFunction n → ℂ}

theorem PathBound.weaken {C : ℝ} (h : PathBound d B F) (hl : B ≤ C) : PathBound d C F := by
  intro J _ R w
  obtain ⟨P,hp⟩ := h J R w
  exact ⟨P,hp.trans (mul_le_mul_of_nonneg_right hl (variation_nonneg ..))⟩

theorem PathBound.const {z : ℂ} (hz : ‖z‖ ≤ B) :
    PathBound 0 B (fun _ : BooleanFunction n => z) := by
  intro J _ R w
  refine ⟨Policy.fixed (fun i => Fin.elim0 i),?_⟩
  have he (P : Policy n 0) (u : BooleanFunction n) (y : BitString 0) : P.consistent u y :=
    fun i => Fin.elim0 i
  simp only [response,← sum_mul,← Complex.ofReal_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    variation,Fintype.sum_unique,he,ite_true]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

theorem PathBound.choose (x : BitString n) {G : Bool → BooleanFunction n → ℂ}
    (h : ∀ b, PathBound d B (G b)) :
    PathBound (d+1) B (fun u => G (u x) u) := by
  intro J _ R w
  choose P hp using fun b => h b J R (restrict R w x b)
  refine ⟨branch x P,?_⟩
  rw [response_branch,variation_branch,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun b _ => hp b)

end Coherent.ClassicalPath

end QGCT.Masking
