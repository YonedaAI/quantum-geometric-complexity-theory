module

public import QGCT.Cycles.GateNormal

/-!
# Compact prices for an OR of paired group tests

A single group is tested by whether the visible set hits it. The row
bound counts the pairs of tests. Arbitrary incidence sets remain part
of the marking data.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Rectangles

open Marking Closure
variable {I : Type*}

structure Family (α I : Type*) where
  left : I → Set α
  right : I → Set α

def Hits (S A : Set α) := ∃ a∈S, a∈A

def Family.accepts (D : Family α I) (S : Set α) :=
  ∃ i, Hits S (D.left i) ∧ Hits S (D.right i)

theorem Family.empty (D : Family α I) : ¬ D.accepts ∅ := by
  simp [accepts,Hits]

theorem Family.monotone (D : Family α I) : Monotone D.accepts := by
  rintro S T h ⟨i,⟨a,ha,he⟩,b,hb,hf⟩
  exact ⟨i,⟨a,h ha,he⟩,b,h hb,hf⟩

abbrev Nodes (I : Type*) := Option (I × Bool)

def children (i : I) : Finset (Nodes I) := {some (i,false),some (i,true)}

def Family.gates (D : Family α I) : Gates α (Nodes I) I where
  marked
    | none => ∅
    | some (i,c) => if c then D.right i else D.left i
  head _ := none
  premise i := children i
  proper i := by simp [children]
  output := none

theorem Family.child (D : Family α I) (S : Set α) (i : I) (c : Bool) :
    some (i,c)∈D.gates.eval S ↔ Hits S (if c then D.right i else D.left i) := by
  rw [Gates.eval_iff]
  simp [gates,Hits]

theorem Family.evaluation (D : Family α I) (S : Set α) :
    D.gates.accepts S ↔ D.accepts S := by
  rw [Gates.accepts,Gates.eval_iff]
  have hh (i) : D.gates.premise i ⊆ D.gates.eval S ↔
      Hits S (D.left i) ∧ Hits S (D.right i) := by
    change (↑(children i) : Set _) ⊆ D.gates.eval S ↔ _
    simp [children,Set.insert_subset_iff,child]
  simp only [hh]
  simp [gates,accepts]

variable [Fintype I]

theorem Family.arity (D : Family α I) :
    D.gates.arity=2*Fintype.card I := by
  have hh (i) : Fintype.card (D.gates.premise i)=2 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (↥(children i))=2
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,children,card_pair (by simp)]
  simp [Gates.arity,hh,mul_comm]

theorem Family.row_bound (D : Family α I) :
    D.gates.retainedCount ≤ 60*Fintype.card I+28 := by
  have h := D.gates.retained_bound
  simp only [Nodes,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,D.arity] at h
  omega

universe u

theorem Family.price (D : Family α I) :
    ∃ E : Form α (Fin D.gates.retainedCount), ∀ (K : Type u) [Field K],
      Realizes K E.pool D.gates.reducedBase D.accepts := by
  obtain ⟨E,he⟩ := D.gates.normal_price.{u}
  refine ⟨E,fun K _ S => ?_⟩
  simpa only [D.evaluation] using he K S

end Rectangles

end Switching

end QGCT.Cycles
