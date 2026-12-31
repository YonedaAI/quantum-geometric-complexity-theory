module

public import QGCT.Cycles.Occurrences

/-!
# Linear size in the total number of variables, checks and incidences
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Checks

variable {V Q : Type*}
variable {R : Rules α V Q} {b : V → Bool} {q r : Q} {v : V} {c e t : Bool}
  {x : Rail V Q} {d : Option V}

open Contract
variable [Fintype V] [Fintype Q]

theorem body_expense (R : Rules α V Q) (L : List Q) :
    expense ((body R L).map (project (retained R))) ≤
      4 * (L.map (fun q => Fintype.card (Incident R q))).sum := by
  induction L with
  | nil => simp [body]
  | cons q L ih =>
    change expense (project (retained R) (tap R q false) ::
      project (retained R) (tap R q true) :: (body R L).map (project (retained R))) ≤ _
    rw [expense_cons,expense_cons,List.map_cons,List.sum_cons]
    have h₁ := tap_events R q false
    have h₂ := tap_events R q true
    omega

theorem short_expense (R : Rules α V Q) :
    expense (short R) ≤ 3*Fintype.card (Used R)+4*occurrences R := by
  have h := body_expense R (order Q)
  rw [← List.sum_toFinset _ order_nodup,show (order Q).toFinset=univ from by
    ext;simp] at h
  have h₁ := events_le (project (retained R) (junction R false))
  have h₂ := events_le (project (retained R) (junction R true))
  have h₃ := events_le (cleanup (α:=α) (Set.range ((sparseTwist R).symm ∘ start R)))
  have h₄ : Fintype.card (Subtype (retained R))=Fintype.card (Used R) := rfl
  unfold occurrences
  simp only [short,close,sparse,stages,List.map_append,List.map_cons,List.map_nil,
    expense_append,expense_cons,expense_nil]
  omega

theorem compact_bound (R : Rules α V Q) :
    Fintype.card (Used R)+expense (short R) ≤
      8*Fintype.card V + 8*Fintype.card Q + 12*occurrences R := by
  have h := short_expense R
  have h' := used_bound R
  omega

end Checks

end Switching

end QGCT.Cycles
