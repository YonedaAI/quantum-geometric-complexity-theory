module

public import QGCT.Centered.Profile
public import QGCT.Cycles.Rank

/-!
# Counting strict transitions gives the sharp linear rank bound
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
variable {t : ℕ} (c : Clock t F G)

def point (i : I) := if c.height (F i) < c.height (G i) then 1 else 0

def weight (i : I) := (2*t) / c.period i

lemma weight_step (i : I) : c.weight (c.move i) = c.weight i := by
  rw [weight,weight,c.period_step]

lemma count (i : I) :
    c.weight i * c.height (F i) + (2*t)*c.point i + c.weight i =
    c.weight i * c.height (G i) + 2*t := by
  obtain ⟨hi,he,_⟩ := c.data i
  have hm : c.weight i * c.period i = 2*t := Nat.div_mul_cancel (c.division i).2
  unfold point
  rcases lt_or_eq_of_le (show c.height (F i)+1 ≤ c.period i by omega) with lt|eq
  · rw [Nat.mod_eq_of_lt lt] at he
    rw [ite_eq_left (by omega),he]
    ring
  · rw [eq,Nat.mod_self] at he
    rw [ite_eq_right (by omega),he,mul_zero,mul_zero,add_zero,zero_add,
      ← Nat.mul_succ,Nat.succ_eq_add_one,eq,hm]

variable [Fintype I]

theorem count_sum :
    ∑ i, (2*t - c.weight i) = 2*t * #{i | c.height (F i) < c.height (G i)} := by
  have hs := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => c.count i)
  have htel : (∑ i, c.weight i * c.height (F i)) =
      ∑ i, c.weight i * c.height (G i) := by
    apply Fintype.sum_equiv c.move
    intro i
    rw [c.weight_step,← c.link]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,htel,
    ← Finset.mul_sum] at hs
  simp only [point,sum_boole,Nat.cast_id] at hs
  have hd (i : I) : 2*t - c.weight i + c.weight i = 2*t :=
    Nat.sub_add_cancel (Nat.div_le_self _ _)
  have he := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => hd i)
  rw [sum_add_distrib] at he
  omega

theorem lower {K : Type*} [Field K] [DecidableEq I]
    {A : Matrix I I K} (h : LabelSupport F G A) :
    ∑ i, (2*t - c.weight i) ≤ 2*t * (A-1).rank := by
  rw [c.count_sum]
  have he : LabelSupport (c.height ∘ F) (c.height ∘ G) A :=
    fun y x hx => congrArg c.height (h y x hx)
  have ht := he.order_bound (Equiv.refl I)
  have heq : basisMap K (Equiv.refl I) = 1 := by
    ext x y
    simp [basisMap_apply,Matrix.one_apply]
  rw [heq] at ht
  exact Nat.mul_le_mul_left (2*t) ht

end Clock
end QGCT.Centered
