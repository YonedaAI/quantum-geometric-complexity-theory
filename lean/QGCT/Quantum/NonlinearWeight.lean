module

public import QGCT.Quantum.NonlinearLegend

/-!
# An influence bound independent of the number of attached signals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical

variable [Fintype I]

def directional {A : Type} (F : (I → Bool) → A) (i : I) :=
  ∑ x, paid (fun y (_ : Unit) => F y) x i ()

lemma weight_eq {A : Type} (F : (I → Bool) → A) : weight F = ∑ i, directional F i :=
  sum_comm

lemma directional_le {A : Type} (F : (I → Bool) → A) (i : I) : directional F i ≤ volume I := by
  calc
    _ ≤ ∑ _x : I → Bool, 1 := sum_le_sum fun _ _ => by unfold paid; split <;> decide
    _ = _ := by simp [volume]

lemma code_cost (i : I) (e : code P b (Echo.flip x i) ≠ code P b x) :
    volume I ≤ 4*directional P i := by
  have hn := mt code_iff.mpr e
  push Not at hn
  obtain ⟨Q,hq⟩ := hn
  obtain ⟨a,h,f⟩ := Q.property
  apply h.trans
  apply Nat.mul_le_mul_left
  calc
    _ = ∑ _y ∈ fiber P b, 1 := by simp
    _ = ∑ y ∈ fiber P b, paid (fun z (_ : Unit) => P z) y i () := by
      apply sum_congr rfl
      intro y hy
      have he : P (Echo.flip y i) ≠ P y :=
        fun t => a.toggle i hq y (f _ _ (t.trans (fiber_iff.mp hy)) (fiber_iff.mp hy))
      simp [paid,he]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

lemma legend_directional (P : (I → Bool) → Bool) (i : I) :
    directional (legend P) i ≤ 4*directional P i := by
  by_cases h : ∀ b x, code P b (Echo.flip x i) = code P b x
  · calc
      _ = directional P i := by
        apply sum_congr rfl
        intro x _
        simp [paid,legend,h]
      _ ≤ _ := by omega
  push Not at h
  obtain ⟨b,x,hx⟩ := h
  exact (directional_le _ _).trans (code_cost i hx)

/-- Every controlled affine output that changes in direction i forces
the root to change on a quarter of the cube in that direction. -/
lemma legend_weight (P : (I → Bool) → Bool) : weight (legend P) ≤ 4*weight P := by
  rw [weight_eq,weight_eq,mul_sum]
  exact sum_le_sum fun i _ => legend_directional P i


end QGCT.Quantum.Nonlinear
