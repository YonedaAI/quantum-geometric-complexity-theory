module

public import QGCT.Sight.Cylinders

/-!
# Disjoint SAT answers force quantum query cost on a polynomial-time promise
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Sight

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Catalog.Split
variable {n : ℕ}

variable {Z : Type*} [Fintype Z]

/-- Each workspace may have arbitrary finite size. The final effect reports rejection. -/
structure Process (X : Type) (Z : Type*) [Fintype X] [Fintype Z] where
  initial : QuerySpace X Z
  unit : ‖initial‖ = 1
  evolve : ℕ → QuerySpace X Z ≃ₗᵢ[ℂ] QuerySpace X Z
  steps : ℕ
  measure : Module.End ℂ (QuerySpace X Z)
  effect : IsEffect measure

abbrev Experiment (n : ℕ) (Z : Type*) [Fintype Z] := Process (Address n) Z

variable {X I : Type} [Fintype X] [Fintype I]

def result (D : Process X Z) (f : X → Bool) :=
  prob D.measure (queryRun D.initial D.evolve (bitOracle Z f) D.steps)

theorem obstruction (D : Process X Z) (g : X → Bool) (f : I → X → Bool)
    (hg : ∀ w, g w = false)
    (ho : ∀ i j w, f i w = true → f j w = true → i = j)
    (ht : 2/3 ≤ result D g) (hs : ∀ i, result D (f i) ≤ 1/3) :
    Fintype.card I ≤ 36 * D.steps^2 := by
  have hr (w : X) : (univ.filter fun i => g w ≠ f i w).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp only [mem_filter,hg] at hi hj
    exact ho i j w (Bool.eq_true_of_not_eq_false (Ne.symm hi.2))
      (Bool.eq_true_of_not_eq_false (Ne.symm hj.2))
  have hp (i : I) : 1/3 ≤ |result D g - result D (f i)| :=
    le_trans (by linarith only [ht,hs i]) (le_abs_self _)
  simpa only [mul_one] using
    bit_query_count_lower_bound D.initial D.unit D.evolve g f 1 hr D.steps D.measure D.effect hp

theorem cost (D : Experiment n Z) (S : Finset (Label n)) (t : Label n)
    (ht : 2/3 ≤ result D (no t))
    (hs : ∀ z ∈ S, result D (yes z) ≤ 1/3) :
    S.card ≤ 36 * D.steps^2 := by
  simpa only [Fintype.card_coe] using
    obstruction D (no t) (fun z : S => yes z.val) (no_zero t)
      (fun _ _ _ hi hj => Subtype.ext (disjoint hi hj)) ht (fun z => hs z.val z.property)

theorem hidden (D : Experiment n Z)
    (ht : ∀ t, 2/3 ≤ result D (no t))
    (hs : ∀ z, result D (yes z) ≤ 1/3) :
    2^(n+1) ≤ 36 * D.steps^2 := by
  simpa [Label,BitString] using cost D univ (fun _ => false)
    (ht _) (fun z _ => hs z)
end QGCT.Sight
