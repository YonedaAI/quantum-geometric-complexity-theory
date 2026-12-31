module

public import QGCT.Cycles.ProfileSize
public import QGCT.Cycles.ClauseCost
public import Mathlib.Data.Fintype.Perm

/-!
# Factorial clause complexity with a linear number of rows

Each mark specifies a position of a permutation matrix. The predicate
is true when the retained positions cannot be simultaneously occupied.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

open Quantified

def agrees (D : Tables α I) (π : Equiv.Perm I) := {a | ∀ i, D.left a i=D.right a (π i)}

theorem balanced_iff (D : Tables α I) (S : Set α) :
    Balanced D S ↔ ∃ π : Equiv.Perm I, S ⊆ agrees D π := by
  constructor
  · exact fun ⟨π,h⟩ => ⟨π,fun a ha i => h i a ha⟩
  exact fun ⟨π,h⟩ => ⟨π,fun i a ha => h ha i⟩

theorem profile_clauses (D : Tables α I) : Clauses (differs D) (fun _ => ∅) (agrees D) := by
  intro S
  simp only [differs,balanced_iff,not_exists,Set.empty_subset,true_and]

theorem loss_bound [Fintype α] [Fintype I] (D : Tables α I) :
    Fintype.card (Losses (differs D)) ≤ Nat.factorial (Fintype.card I) := by
  simpa only [Fintype.card_perm] using (profile_clauses D).lower

def edges (I : Type*) : Tables (I × I) I where
  left a i := decide (i=a.1)
  right a j := decide (j=a.2)

def graph (π : Equiv.Perm I) : Set (I × I) := {a | π a.1=a.2}

theorem agrees_edges (π : Equiv.Perm I) : agrees (edges I) π=graph π := by
  ext a
  constructor
  · intro h
    simpa [edges,graph] using (h a.1).symm
  intro h i
  change π a.1=a.2 at h
  simp [edges,← h]

theorem graph_le {π σ : Equiv.Perm I} (h : graph π ⊆ graph σ) : σ=π :=
  Equiv.ext fun i => h (a:=(i,π i)) rfl

def collision (I : Type*) (S : Set (I × I)) := ¬ ∃ π : Equiv.Perm I, S ⊆ graph π

theorem collision_eq (I : Type*) : collision I=differs (edges I) := by
  funext S
  simp only [collision,differs,balanced_iff,agrees_edges]

theorem graph_maximal (π : Equiv.Perm I) :
    Maximal (fun S => ¬ collision I S) (graph π) := by
  refine ⟨fun h => h ⟨π,Set.Subset.rfl⟩,?_⟩
  intro S hs hh
  obtain ⟨σ,hσ⟩ := not_not.mp hs
  rw [graph_le (hh.trans hσ)] at hσ
  exact hσ

theorem loss_exact [Fintype I] :
    Fintype.card (Losses (collision I)) = Nat.factorial (Fintype.card I) := by
  refine le_antisymm ?_ ?_
  · rw [collision_eq]
    exact loss_bound _
  rw [← Fintype.card_perm]
  apply Fintype.card_le_of_injective (fun π : Equiv.Perm I =>
    (⟨graph π,graph_maximal π⟩ : Losses (collision I)))
  intro π σ h
  exact graph_le (le_of_eq (congrArg Subtype.val h.symm))

theorem clauses_lower [Fintype I] [Fintype X] {A B : X → Set (I × I)}
    (h : Clauses (collision I) A B) :
    Nat.factorial (Fintype.card I) ≤ Fintype.card X :=
  loss_exact.symm.trans_le h.lower

universe u

theorem factorial_price (I : Type*) [Fintype I] [Nonempty I] :
    ∃ r b, r≤14*Fintype.card I+1 ∧ b≤11*Fintype.card I ∧
      ∃ E : Form (I × I) (Fin r), ∀ (K : Type u) [Field K],
        Realizes K E.pool b (collision I) := by
  rw [collision_eq]
  exact ⟨_,_,row_bound _,base_bound _,linear_price.{u} _⟩

end Profiles

end Switching

end QGCT.Cycles
