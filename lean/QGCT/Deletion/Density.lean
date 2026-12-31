module

public import QGCT.Deletion.Avoidance

/-!
# Exponential density estimates for local error screens
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {k : ℕ} {B : Bits k → Prop} {P Q : Word → Prop}

theorem density_mono (h : ∀ x, P x → Q x) (n : ℕ) : density P n ≤ density Q n := by
  let g (x : {x : Bits n // P (List.ofFn x)}) : {x : Bits n // Q (List.ofFn x)} :=
    ⟨x.val,h _ x.property⟩
  have hi : Function.Injective g := by
    intro x y he
    exact Subtype.ext (congrArg (fun t : {w : Bits n // Q (List.ofFn w)} => t.val) he)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hi))
    (by positivity)

theorem density_bound (h : ∀ x, P x → Windows B x) (n : ℕ) :
    density P n ≤ (Fintype.card {z // B z} / (2:ℝ)^k) ^ (n/k) := by
  refine (density_mono h n).trans ?_
  suffices ht : ∀ q r, density (Windows B) (k*q+r) ≤
      (Fintype.card {z // B z} / (2:ℝ)^k) ^ q by
    simpa only [Nat.div_add_mod] using ht (n/k) (n%k)
  intro q r
  unfold density
  rw [pow_add,pow_mul,div_pow,div_le_div_iff₀ (by positivity) (by positivity),
    ← mul_assoc,mul_right_comm _ (((2:ℝ)^k)^q)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast iterate_windows B q r

theorem density_compl (P : Word → Prop) (n : ℕ) :
    density (fun x => ¬ P x) n = 1 - density P n := by
  let A := fun x : Bits n => P (List.ofFn x)
  have he : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]
  unfold density
  let _ : Fintype {x // ¬ A x} := @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _
  change (Fintype.card {x // ¬ A x} : ℝ) / 2^n = 1 - (Fintype.card {x // A x} : ℝ) / 2^n
  rw [Fintype.card_subtype_compl A,Nat.cast_sub (Fintype.card_subtype_le A),he]
  push_cast
  field_simp
end QGCT.Deletion
