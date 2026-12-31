module

public import QGCT.Cycles.Carries

/-!
# A binary-mark network for local gate checks

A variable chooses one of two branches. A visible input can forbid the
true branch of a variable. Each check has tracks entering and leaving
its test for every variable, with a common entry and a common exit.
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

structure Rules (α V Q : Type*) where
  guard : V → Set α
  accepts : Q → V → Option Bool

variable {R : Rules α V Q} {b : V → Bool} {q : Q} {v : V}

def Allowed (R : Rules α V Q) (S : Set α) (b : V → Bool) :=
  ∀ v, b v=true → ∀ a∈S, a∉R.guard v

def Pass (R : Rules α V Q) (b : V → Bool) (q : Q) :=
  ∃ v, R.accepts q v=some (b v)

def Feasible (R : Rules α V Q) (S : Set α) :=
  ∃ b, Allowed R S b ∧ ∀ q, Pass R b q

abbrev Wire (V Q : Type*) := V ⊕ Q

abbrev Rail (V Q : Type*) := (V × Bool) ⊕ (Q × Option V × Bool)

def branch (v : V) (a : Bool) : Rail V Q := .inl (v,a)

def port (q : Q) (d : Option V) (c : Bool) : Rail V Q := .inr (q,d,c)

@[simp] theorem branch_eq {v w : V} {a b : Bool} :
    branch (Q:=Q) v a=branch w b ↔ v=w ∧ a=b := by simp [branch]

@[simp] theorem port_eq {q r : Q} {d e : Option V} {a b : Bool} :
    port q d a=port r e b ↔ q=r ∧ d=e ∧ a=b := by simp [port]

@[simp] theorem branch_ne {v : V} {q : Q} {a c : Bool} {d : Option V} :
    branch v a≠port q d c := by simp [branch,port]

@[simp] theorem port_ne {v : V} {q : Q} {a c : Bool} {d : Option V} :
    port q d c≠branch v a := Ne.symm branch_ne

def state (b : V → Bool) (f : Q → Option V) (p : Q → Bool) : Wire V Q → Rail V Q
  | .inl v => branch v (b v)
  | .inr q => port q (f q) (p q)

theorem state_injective (b : V → Bool) (f : Q → Option V) (p : Q → Bool) :
    Function.Injective (state b f p) := by
  rintro (v|q) (w|r) h <;> simp [state] at h ⊢ <;> exact h.1

def entry : Wire V Q → Rail V Q := state (fun _ => false) (fun _ => none) (fun _ => false)
def exit : Wire V Q → Rail V Q := state (fun _ => false) (fun _ => none) (fun _ => true)

def twist : Equiv.Perm (Rail V Q) where
  toFun
    | .inl p => .inl p
    | .inr (q,d,c) => .inr (q,d,!c)
  invFun
    | .inl p => .inl p
    | .inr (q,d,c) => .inr (q,d,!c)
  left_inv x := by rcases x with p|⟨q,d,c⟩ <;> simp
  right_inv x := by rcases x with p|⟨q,d,c⟩ <;> simp

@[simp] theorem twist_entry (i : Wire V Q) : twist.symm (entry i)=exit i := by cases i <;> rfl

/-- At the fork, visible input marks can prevent selecting the true
branch. At the merge, both branches are available without a guard. -/
def junction (R : Rules α V Q) (c : Bool) : Stage α (Rail V Q) where
  key
    | .inl (v,_) => branch v false
    | .inr (q,d,t) => port q (if t=c then none else d) t
  bit a
    | .inl (v,b) => !c && b && decide (a∈R.guard v)
    | .inr _ => false

/-- At the inlet the unused branch can receive a signal from a check.
At the outlet that same branch can deliver it to the corresponding exit. -/
def tap (R : Rules α V Q) (q : Q) (c : Bool) : Stage α (Rail V Q) where
  key
    | .inl p => .inl p
    | .inr (r,d,t) => if r=q ∧ t=c then
        match d with
        | none => port r d t
        | some v => match R.accepts q v with
          | none => port r d t
          | some b => branch v (!b)
      else port r d t
  bit _ _ := false

def body (R : Rules α V Q) (L : List Q) :=
  L.flatMap fun q => [tap R q false,tap R q true]

def stages (R : Rules α V Q) (L : List Q) :=
  [junction R false] ++ body R L ++ [junction R true]

@[simp] theorem body_length (R : Rules α V Q) (L : List Q) :
    (body R L).length=2*L.length := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    simp only [body,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

@[simp] theorem stages_length (R : Rules α V Q) (L : List Q) :
    (stages R L).length=2*L.length+2 := by simp [stages]

end Checks

end Switching

end QGCT.Cycles
