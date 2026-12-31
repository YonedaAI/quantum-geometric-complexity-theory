module

public import QGCT.Masking.ScalarDetect

/-!
# The support bound for functions of bounded degree on subsets

A squarefree monomial indexed by S evaluates to one on subsets
containing S and to zero elsewhere. For a sum of these monomials,
a difference in one coordinate lowers the degree by one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions.Binary

variable {X : Type*} [DecidableEq X] {m : ℕ}

inductive Degree (m : ℕ) : (Finset X → ℝ) → Prop
  | term (S : Finset X) (c : ℝ) (hs : S.card ≤ m) :
      Degree m (fun V => if S ⊆ V then c else 0)
  | add {f g : Finset X → ℝ} (hf : Degree m f) (hg : Degree m g) :
      Degree m (fun V => f V + g V)

variable {f g : Finset X → ℝ}

theorem Degree.constant (m : ℕ) (c : ℝ) : Degree m (fun _ : Finset X => c) := by
  simpa using Degree.term (X := X) (m := m) ∅ c (by simp)

theorem Degree.total {I : Type*} (A : Finset I) (u : I → Finset X → ℝ)
    (hu : ∀ i, Degree m (u i)) : Degree m (fun V => ∑ i ∈ A, u i V) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using constant (X := X) m 0
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (hu i).add ih

theorem Degree.zero_eq (h : Degree 0 f) (U V : Finset X) : f U = f V := by
  induction h with
  | term S c hs =>
    have : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [this]
  | add _ _ ih₁ ih₂ => simp [ih₁,ih₂]

def difference (x : X) (f : Finset X → ℝ) (V : Finset X) : ℝ :=
  f (insert x V) - f (V.erase x)

theorem Degree.difference (h : Degree (m+1) f) (x : X) :
    Degree m (Binary.difference x f) := by
  induction h with
  | term S c hs =>
    by_cases hx : x ∈ S
    · have he : Binary.difference x (fun V => if S ⊆ V then c else 0) =
          fun V => if S.erase x ⊆ V then c else 0 := by
        funext V
        have he : S ⊆ insert x V ↔ S.erase x ⊆ V := by grind
        have hn : ¬ S ⊆ V.erase x := by grind
        simp [Binary.difference,he,hn]
      rw [he]
      exact term _ _ (by rw [card_erase_of_mem hx];omega)
    have he : Binary.difference x (fun V => if S ⊆ V then c else 0) = fun _ => 0 := by
      funext V
      have he : S ⊆ insert x V ↔ S ⊆ V.erase x := by grind
      simp [Binary.difference,he]
    rw [he]
    exact constant _ _
  | @add f g _ _ ih₁ ih₂ =>
    have he : Binary.difference x (fun V => f V + g V) =
        fun V => Binary.difference x f V + Binary.difference x g V := by
      funext
      unfold Binary.difference
      ring
    rw [he]
    exact ih₁.add ih₂

end Positions.Binary

end QGCT.Masking
