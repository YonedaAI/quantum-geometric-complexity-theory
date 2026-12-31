module

public import QGCT.Centered.Product

/-!
# Uniform rank formula for mixed cycle lengths
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Matrix QGCT.Transport QGCT.GeometricComplexity
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
variable {I J T : Type*} {F G : I → J}

namespace Clock

variable {t : ℕ} (c : Clock t F G) [Fintype I]

def shortCount := Fintype.card {i // ¬ c.long (F i)}

theorem total :
    (∑ i, (2*t - c.weight i)) + (Fintype.card I + c.shortCount) =
      2*t * Fintype.card I := by
  have he (i : I) : 2*t - c.weight i + (1 + if ¬ c.long (F i) then 1 else 0) = 2*t := by
    have ht := c.pos
    by_cases h : c.long (F i)
    · simp only [weight,period,ite_eq_left h,ite_eq_right (not_not.mpr h),Nat.div_self
        (show 0 < 2*t by omega)]
      omega
    · have hh : (2*t)/t = 2 := Nat.mul_div_cancel _ ht
      simp only [weight,period,ite_eq_right h,ite_eq_left h,hh]
      omega
  have hs := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_const,sum_const,card_univ,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm (Fintype.card I)] at hs
  simpa only [shortCount,Fintype.card_subtype,Nat.cast_id] using hs

theorem short_product (T : Type*) [Nonempty T] [Fintype T] [DecidableEq T] :
    (c.product T).shortCount = c.shortCount ^ Fintype.card T := by
  let e : {x : T → I // ¬ ∃ i, c.long (F (x i))} ≃ (T → {i // ¬ c.long (F i)}) :=
    { toFun := fun x i => ⟨x.val i,fun h => x.property ⟨i,h⟩⟩
      invFun := fun y => ⟨fun i => (y i).val,by rintro ⟨i,h⟩;exact (y i).property h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold shortCount
  rw [← Fintype.card_fun]
  exact Fintype.card_congr e

theorem optimum [DecidableEq I] {K : Type*} [Field K] :
    2*t * (basisMap K c.move - 1).rank + (Fintype.card I + c.shortCount) =
      2*t * Fintype.card I := by
  rw [QGCT.Cycles.orbit_rank_general c.move c.period c.division c.exact_period]
  exact c.total

end Clock
end QGCT.Centered
