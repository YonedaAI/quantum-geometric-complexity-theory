module

public import QGCT.Joint.Robust
public import QGCT.Resilience.Tests

/-!
# The same price using only quadratically many products of actual Frobenius readings
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {A E : Type*} [Fintype A] [Fintype E] {V : E → Matrix A (Sector f n b) ℂ}
open TensorPricing
open Resilience
variable {D : Type*} [PseudoMetricSpace D] {x y : D}
  {ε : ℕ → ℝ} {v : Place k}
open GeometricComplexity
variable {I J : Type*} [Fintype I] [DecidableEq I]

def products (M : J → Matrix I I ℂ) (S : Finset J) : Matrix I I ℂ :=
  wordOperator M S.toList

theorem phase_products (hv : Odd (degree v)) (F : J → I → Bool) :
    products (fun u => atPlace k p v (F u)) = fun S => Phase.matrix (fused F S) := by
  funext S
  have hh := parityProbe_word (fun i u => F u i) S.toList S.nodup_toList
  rw [Finset.toList_toFinset] at hh
  simp only [products,odd k p hv,←hh,fused]

theorem compressed (hv : Odd (degree v)) (f : Word → Bool) (n : ℕ) (b : Bool) :
    ∃ R ⊆ samples f n b, R.card < width f n b ∧ ∃ H ⊆ R.powerset,
      H.powerset.card ≤ (width f n b)^2 ∧
      ∀ (x y : D) (e : ℝ), 0 ≤ e →
      IsLeast (Resilience.budget x y
        (products (fun u => atPlace k p v (phase f n b u))) H e)
        (dist x y * bits (demand e (width f n b))) := by
  obtain ⟨R,hR,hr,H,hH,hc,hd⟩ := design (distinguished f n b)
  refine ⟨R,hR,hr,H,hH,hc,fun x y e he => ?_⟩
  rw [phase_products k p hv]
  exact Resilience.price hd he x y
end QGCT.Joint
