module

public import QGCT.Cycles.CheckSize
public import QGCT.Cycles.GatePrice

/-!
# One linear bound for arbitrary finite systems of monotone gates

The wire alphabet and all mark sets are unrestricted. The incidence count
is the total number of inputs across the directed hyperedges.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Closure

variable {V P : Type*}

open Checks

variable {C : Gates α V P} {b : V → Bool} {p : P}

variable [Fintype V] [Fintype P]

omit [Fintype P] in
theorem Gates.output_incidence (C : Gates α V P) :
    Fintype.card (Incident C.rules none) ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro x y
  have h (z : Incident C.rules none) : z.val=C.output := by
    by_contra hn
    exact z.property (by simp [rules,hn])
  exact Subtype.ext ((h x).trans (h y).symm)

omit [Fintype P] in
theorem Gates.edge_incidence (C : Gates α V P) (p : P) :
    Fintype.card (Incident C.rules (some p)) ≤ Fintype.card (C.premise p)+1 := by
  let f : Option (C.premise p) → Incident C.rules (some p)
    | none => ⟨C.head p,by simp [rules]⟩
    | some v => ⟨v.val,by simp [rules,v.property]; split <;> simp⟩
  have hf : Function.Surjective f := by
    intro v
    by_cases hv : v.val=C.head p
    · exact ⟨none,Subtype.ext hv.symm⟩
    have hm : v.val∈C.premise p := by
      by_contra hn
      exact v.property (by simp [rules,hv,hn])
    exact ⟨some ⟨v.val,hm⟩,rfl⟩
  simpa only [Fintype.card_option] using Fintype.card_le_of_surjective f hf

def Gates.arity (C : Gates α V P) := ∑ p, Fintype.card (C.premise p)

theorem Gates.incidence_bound (C : Gates α V P) :
    occurrences C.rules ≤ 1 + (C.arity + Fintype.card P) := by
  rw [occurrences,Fintype.sum_option]
  apply Nat.add_le_add C.output_incidence
  have h := Finset.sum_le_sum (s:=univ) (fun p _ => C.edge_incidence p)
  simpa [arity,Finset.sum_add_distrib] using h

def fixedExpense {Q : Type*} [Fintype Q] (R : Rules α V Q) :=
  Contract.expense (short R)

def Gates.retainedCount (C : Gates α V P) :=
  Fintype.card (Used C.rules) + fixedExpense C.rules

def Gates.reducedBase (C : Gates α V P) := fixedExpense C.rules

theorem Gates.retained_bound (C : Gates α V P) :
    C.retainedCount ≤ 8*Fintype.card V+20*Fintype.card P+12*C.arity+20 := by
  have h := compact_bound C.rules
  rw [Fintype.card_option] at h
  have h' := C.incidence_bound
  unfold retainedCount fixedExpense
  omega

universe u

theorem Gates.linear_price (C : Gates α V P) :
    ∃ M : BinaryPool α (Fin C.retainedCount) (Row (short C.rules)),
      ∀ (K : Type u) [Field K] (S : Set α),
        IsLeast (ranks K M S) (C.reducedBase + if C.accepts S then 1 else 0) := by
  obtain ⟨M,hM⟩ := compact_price.{u} C.rules
  refine ⟨M,fun K _ S => ?_⟩
  obtain ⟨hb,hp⟩ := C.fallback S
  have h := hM K S none _ hb hp
  simp only [rules_iff,ite_not] at h
  unfold reducedBase fixedExpense
  convert! h using 2

end Closure

end Switching

end QGCT.Cycles
