module

public import QGCT.Cycles.GateSize
public import QGCT.Cycles.CircuitPrice

/-!
# Linear row count for shared binary monotone circuits

Each vertex has at most two hyperedges and at most two premise
occurrences across all its hyperedges. Repeated children are allowed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Binary

variable {V : Type*}

open Closure

def Gate.pin (g : Gate α V) (c : Bool) (w : V) : Bool :=
  match g with
  | .both x _ => decide (w=x)
  | _ => c

theorem Gate.pin_injective (g : Gate α V) {i j : Bool} {v w : V}
    (hi : g.active i) (hj : g.active j) (hv : v∈g.premise i) (hw : w∈g.premise j)
    (he : g.pin i v=g.pin j w) : i=j ∧ v=w := by
  cases g with
  | input | const => simp [premise] at hv
  | both x y =>
    simp only [premise,Set.mem_insert_iff,Set.mem_singleton_iff] at hv hw
    have hi' : i=false := hi
    have hj' : j=false := hj
    refine ⟨hi'.trans hj'.symm,?_⟩
    simp [pin] at he
    grind
  | either x y =>
    have h : i=j := he
    subst j
    simp only [premise,Set.mem_singleton_iff] at hv hw
    exact ⟨rfl,hv.trans hw.symm⟩

namespace Circuit

variable [Fintype V] (D : Circuit α V)

theorem arity_bound : D.gates.arity ≤ 2*Fintype.card V := by
  let f : (Σ p, D.gates.premise p) → V × Bool :=
    fun ⟨p,w⟩ => (p.val.1,(D.gate p.val.1).pin p.val.2 w.val)
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨v,i⟩,hi⟩,⟨x,hx⟩⟩ ⟨⟨⟨w,j⟩,hj⟩,⟨y,hy⟩⟩ he
    change (v,(D.gate v).pin i x)=(w,(D.gate w).pin j y) at he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := (D.gate v).pin_injective hi hj hx hy he
    rfl
  have h := Fintype.card_le_of_injective f hf
  simpa only [Gates.arity,Fintype.card_sigma,Fintype.card_prod,Fintype.card_bool,
    mul_comm] using h

theorem linear_bound : D.gates.retainedCount ≤ 72*Fintype.card V+20 := by
  have h := D.gates.retained_bound
  have h' := D.edge_bound
  have h'' := D.arity_bound
  omega

universe u

theorem linear_price :
    D.gates.retainedCount ≤ 72*Fintype.card V+20 ∧
    ∃ M : BinaryPool α (Fin D.gates.retainedCount) (Row (Checks.short D.gates.rules)),
      ∀ (K : Type u) [Field K] (S : Set α),
        IsLeast (ranks K M S) (D.gates.reducedBase + if D.accepts S then 1 else 0) :=
  ⟨D.linear_bound,D.gates.linear_price⟩

end Circuit

end Binary

end Switching

end QGCT.Cycles
