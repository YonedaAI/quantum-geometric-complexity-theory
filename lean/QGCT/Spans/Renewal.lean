module

public import QGCT.Spans.Coupling

/-!
# Canceling the repeated charge for the first sparse sample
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

open Restrictions

def demand (r : Row n) (C : Code n) (y : Trial n) :=
  gain r C (candidate y)

def service (k : ℕ) (r : Row n) (C : Code n) (z : Pair n) :=
  invoice k r (extend C (candidate z.2)) (candidate z.1)

theorem reassess (r : Row n) (hk : ∀ y, Room k r (extend C (candidate y))) (μ ν : Law Bool)
    (hμ : μ.wt true = 4*ν.wt true) (hu : 4*ν.wt true ≤ 1)
    (hb : (outside C r.points).card*ν.wt true ≤ 1/16) :
    2 * (coins (Fin n) ν).mean (demand r C) ≤
      (two_draws n μ ν).mean (fun z => demand r C z.2 + service k r C z) := by
  let Ω := (outside C r.points).powerset
  let v (A : Finset (Fin n)) := gain r C (bundle A)
  let P := merged C r.points
  let M := two_draws n μ ν
  let F (z : Pair n) := demand r C z.2 + service k r C z
  have hh : ∑ A ∈ Ω, v A * M.prob (P A) ≤ M.mean F := by
    refine M.separate Ω P (fun _ => add_nonneg (gain_pos _ _ _) (invoice_pos _ _ _ _))
      (fun _ _ _ _ _ ha hb => unique_merge ha hb) ?_
    rintro A _ z ⟨i,hi,hn,rfl⟩
    exact combine r (hk _) hi hn
  let T := selected C r.points
  have ht (y : Trial n) : T y ∈ Ω := mem_powerset.mpr inter_subset_left
  have he : demand r C = fun y => v (T y) := funext fun y => marginal r C (randomSet y)
  refine le_trans ?_ hh
  rw [he,split_by_pattern _ Ω T ht v,mul_sum]
  apply sum_le_sum
  intro A hA
  by_cases ha : A.Nonempty
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (insert_probability μ ν hμ hu hb (mem_powerset.mp hA) ha) (gain_pos _ _ _)
  rw [not_nonempty_iff_eq_empty.mp ha]
  have hv : v ∅ = 0 := by
    unfold v
    rw [bundle_empty]
    exact gain_of_fit r (fits_mem _ C.zero)
  rw [hv,zero_mul,zero_mul,mul_zero]

theorem renewal (r : Row n) (hk : ∀ y, Room k r (extend C (candidate y))) (μ ν : Law Bool)
    (hμ : μ.wt true = 4*ν.wt true) (hu : 4*ν.wt true ≤ 1)
    (hb : (outside C r.points).card*ν.wt true ≤ 1/16) :
    (coins (Fin n) ν).mean (demand r C) ≤ (two_draws n μ ν).mean (service k r C) := by
  have hh := reassess r hk μ ν hμ hu hb
  have he : (two_draws n μ ν).mean (fun z => demand r C z.2) =
      (coins (Fin n) ν).mean (demand r C) := by
    rw [two_draws,joint_mean]
    exact (coins (Fin n) μ).const ((coins (Fin n) ν).mean (demand r C))
  rw [Law.add,he] at hh
  linarith

end QGCT.Spans
