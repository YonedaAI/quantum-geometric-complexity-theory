module

public import QGCT.Cycles.GatePrice

/-!
# Binary monotone circuits with arbitrary sharing

An input, a constant, an AND or an OR occupies one vertex. Both children
of every binary gate have smaller depth, with no restriction on fanout.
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

inductive Gate (α V : Type*)
  | input (a : α)
  | const (b : Bool)
  | both (x y : V)
  | either (x y : V)

def Gate.value (S : Set α) (A : Set V) : Gate α V → Prop
  | .input a => a∈S
  | .const b => b=true
  | .both x y => x∈A ∧ y∈A
  | .either x y => x∈A ∨ y∈A

def Gate.reads : Gate α V → Set V
  | .input _ | .const _ => ∅
  | .both x y | .either x y => {x,y}

def Gate.marked : Gate α V → Set α
  | .input a => {a}
  | _ => ∅

def Gate.active : Gate α V → Bool → Prop
  | .input _,_ => False
  | .const b,c => b=true ∧ c=false
  | .both _ _,c => c=false
  | .either _ _,_ => True

def Gate.premise : Gate α V → Bool → Set V
  | .input _,_ | .const _,_ => ∅
  | .both x y,_ => {x,y}
  | .either x y,c => {if c then y else x}

theorem Gate.premise_reads (g : Gate α V) (c : Bool) :
    g.premise c ⊆ g.reads := by
  cases g <;> cases c <;> simp [premise,reads]

theorem Gate.value_iff (g : Gate α V) (S : Set α) (A : Set V) :
    g.value S A ↔ (∃ a∈S, a∈g.marked) ∨ ∃ c, g.active c ∧ g.premise c ⊆ A := by
  cases g <;> simp [value,active,marked,premise,Bool.exists_bool,Set.insert_subset_iff]

structure Circuit (α V : Type*) where
  gate : V → Gate α V
  depth : V → ℕ
  earlier : ∀ v w, w∈(gate v).reads → depth w < depth v
  output : V

namespace Circuit

variable (D : Circuit α V)

abbrev Edges := {p : V × Bool // (D.gate p.1).active p.2}

def gates : Gates α V D.Edges where
  marked v := (D.gate v).marked
  head p := p.val.1
  premise p := (D.gate p.val.1).premise p.val.2
  proper _p h := (lt_irrefl _ (D.earlier _ _ (Gate.premise_reads _ _ h)))
  output := D.output

theorem gate_equation (S : Set α) (A : Set V) (v : V) :
    (D.gate v).value S A ↔ (∃ a∈S, a∈D.gates.marked v) ∨
      ∃ p, D.gates.head p=v ∧ D.gates.premise p ⊆ A := by
  rw [Gate.value_iff]
  apply or_congr Iff.rfl
  constructor
  · exact fun ⟨c,hc,h⟩ => ⟨⟨(v,c),hc⟩,rfl,h⟩
  rintro ⟨⟨⟨w,c⟩,hc⟩,rfl,h⟩
  exact ⟨c,hc,h⟩

def eval (S : Set α) := D.gates.eval S

theorem eval_spec (S : Set α) (v : V) :
    v∈D.eval S ↔ (D.gate v).value S (D.eval S) := by
  rw [gate_equation,eval,Gates.eval_iff]

theorem eval_unique (S : Set α) (A : Set V)
    (h : ∀ v, v∈A ↔ (D.gate v).value S A) : D.eval S=A := by
  apply Gates.acyclic_eval D.depth
  · exact fun p w hw => D.earlier _ w (Gate.premise_reads _ _ hw)
  exact fun v => (h v).trans (D.gate_equation _ _ _)

def accepts (S : Set α) := D.output∈D.eval S

end Circuit

end Binary

end Switching

end QGCT.Cycles
