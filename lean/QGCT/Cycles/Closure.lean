module

public import QGCT.Cycles.CheckPrice

/-!
# Monotone gate systems with arbitrary sharing

A directed hyperedge fires when all its inputs are true. Several edges
with the same head implement a disjunction. A vertex can also fire directly
from a visible wire. The semantics uses the least closed set, so cycles
are allowed. On an acyclic graph it agrees with the ordinary gate equations.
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

/-- A premise containing its own conclusion is redundant and is omitted. -/
structure Gates (α V P : Type*) where
  marked : V → Set α
  head : P → V
  premise : P → Set V
  proper : ∀ p, head p ∉ premise p
  output : V

variable {C : Gates α V P} {A : Set V} {v : V}

def Gates.Closed (C : Gates α V P) (S : Set α) (A : Set V) :=
  (∀ v a, a∈S → a∈C.marked v → v∈A) ∧
    ∀ p, C.premise p ⊆ A → C.head p∈A

def Gates.eval (C : Gates α V P) (S : Set α) : Set V :=
  {v | ∀ A, C.Closed S A → v∈A}

def Gates.accepts (C : Gates α V P) (S : Set α) := C.output ∈ C.eval S

theorem Gates.least (h : C.Closed S A) : C.eval S ⊆ A :=
  fun _ hv => hv A h

theorem Gates.closed (C : Gates α V P) (S : Set α) : C.Closed S (C.eval S) := by
  refine ⟨fun v a ha hm A h => h.1 v a ha hm,fun p hp A h => ?_⟩
  exact h.2 p (hp.trans (least h))

theorem Gates.monotone (C : Gates α V P) : Monotone C.eval := by
  intro S T h
  exact least ⟨fun v a ha => (C.closed T).1 v a (h ha),(C.closed T).2⟩

theorem Gates.eval_iff :
    v∈C.eval S ↔ (∃ a∈S, a∈C.marked v) ∨
      ∃ p, C.head p=v ∧ C.premise p ⊆ C.eval S := by
  let B := {x | (∃ a∈S, a∈C.marked x) ∨ ∃ p, C.head p=x ∧ C.premise p ⊆ C.eval S}
  have hb : B ⊆ C.eval S := by
    rintro x (⟨a,ha,hm⟩ | ⟨p,rfl,hp⟩)
    · exact (C.closed S).1 x a ha hm
    exact (C.closed S).2 p hp
  have hc : C.Closed S B :=
    ⟨fun _ a ha hm => .inl ⟨a,ha,hm⟩,fun p hp => .inr ⟨p,rfl,hp.trans hb⟩⟩
  exact ⟨fun h => least hc h,fun h => hb h⟩

/-- Any evaluation by the ordinary gate equations agrees with the least
closure if all input edges point strictly forwards in a common order. -/
theorem Gates.acyclic_eval (depth : V → ℕ)
    (hd : ∀ p w, w∈C.premise p → depth w<depth (C.head p))
    (h : ∀ v, v∈A ↔ (∃ a∈S, a∈C.marked v) ∨
      ∃ p, C.head p=v ∧ C.premise p ⊆ A) : C.eval S=A := by
  have ha : C.Closed S A :=
    ⟨fun v a h' hm => (h v).mpr (.inl ⟨a,h',hm⟩),
      fun p hp => (h _).mpr (.inr ⟨p,rfl,hp⟩)⟩
  refine Set.Subset.antisymm (least ha) ?_
  intro v
  induction v using (measure depth).wf.induction with
  | h v ih =>
    intro hv
    rcases (h v).mp hv with ⟨a,ha,hm⟩|⟨p,rfl,hp⟩
    · exact (C.closed S).1 _ a ha hm
    exact (C.closed S).2 p (fun w hw => ih w (hd p w hw) (hp hw))

theorem Gates.reject_iff :
    ¬ C.accepts S ↔ ∃ A, C.Closed S A ∧ C.output∉A :=
  ⟨fun h => ⟨C.eval S,C.closed S,h⟩,fun ⟨_,ha,hn⟩ h => hn (least ha h)⟩

end Closure

end Switching

end QGCT.Cycles
