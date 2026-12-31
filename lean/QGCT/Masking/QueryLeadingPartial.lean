module

public import QGCT.Masking.QueryLeadingCount
public import CslibFrontier.Computability.Circuit.Boolean.PartialSynthesis

/-!
# Leading coefficient for interpolation with a prescribed denominator

Apply the arbitrary-domain partial synthesis theorem in CslibFrontier.
We allow padding the domain to a chosen cardinality w and replace
log₂ w by p when w is within a fixed exponential factor of 2^p.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.Circuits.Boolean QGCT.Moments
open scoped Classical

namespace Coherent.Leading

open Interpolation (Fits)

variable {n u p w l : ℕ}

def Interpolates (u p w : ℕ) := ∀ n, w ≤ 2^n → ∀ S : Finset (BitString n), #S ≤ w →
  ∀ f : BooleanFunction n, ∃ g : BooleanFunction n,
    Fits S f g ∧ u*p*size g ≤ (u+2)*w + u*p*(24*n)

theorem with_log (hu : 0 < u) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ t : ℕ, 0 < t → 2^t ≤ w → ∀ n, w ≤ 2^n →
      ∀ S : Finset (BitString n), #S ≤ w → ∀ f : BooleanFunction n,
        ∃ g : BooleanFunction n, Fits S f g ∧ u*t*size g ≤ (u+1)*w + u*t*(24*n) := by
  obtain ⟨w₀,h₀⟩ := PartialSynthesis.eventually_complexityOn_le (1/(u:ℝ)) (by positivity)
  refine ⟨w₀,?_⟩
  intro w hw t ht htw n hn S hs f
  obtain ⟨T,hT,hc⟩ := exists_superset_card_eq hs (by simpa only [rows] using hn)
  obtain ⟨C,hC,hE⟩ := exists_computesOn_size_eq_complexityOn (I := interpretation)
    (S := (T : Set (BitString n))) (f := single f)
  let g := fun x => C.eval interpretation x 0
  have hsize : size g ≤ C.size :=
    complexity_le_of_computes C (Circuit.computes_single_iff.mpr (fun _ => rfl))
  refine ⟨g,fun x hx => congrFun (hC (hT hx)) 0,?_⟩
  have hh := h₀ n T (hc ▸ hw) f
  rw [hc,← hE] at hh
  have hp : (t:ℝ) ≤ Real.logb 2 w := by
    have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by positivity : (0:ℝ) < 2^t) (show (2:ℝ)^t ≤ w by exact_mod_cast htw)
    simpa [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using h₁
  have hl : (C.size:ℝ) ≤ (1+1/(u:ℝ))*w / t + 24*n :=
    hh.trans (add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hp) _)
  have hz : (u:ℝ)*t*C.size ≤ (u+1)*w + u*t*(24*n) := by
    have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ u*t)
    convert h₁ using 1
    field_simp
  exact (Nat.mul_le_mul_left _ hsize).trans (by exact_mod_cast hz)

theorem partial_bound (hu : 0 < u) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ p l, l < p → (u+2)*l ≤ p →
      2^p ≤ w*2^l → Interpolates u p w := by
  obtain ⟨w₀,h₀⟩ := with_log hu
  refine ⟨w₀,?_⟩
  intro w hw p l hl hp h n hn S hS f
  have hh : 2^(p-l) ≤ w := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^l)
    rwa [← pow_add,Nat.sub_add_cancel hl.le]
  obtain ⟨g,hg,hc⟩ := h₀ w hw (p-l) (by omega) hh n hn S hS f
  refine ⟨g,hg,?_⟩
  have hm : p*(u+1) ≤ (p-l)*(u+2) := by
    linarith only [hp,congrArg (·*(u+2)) (Nat.sub_add_cancel hl.le)]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p-l)
  linarith only [Nat.mul_le_mul_left p hc,Nat.mul_le_mul_right w hm]

end Coherent.Leading

end QGCT.Masking
