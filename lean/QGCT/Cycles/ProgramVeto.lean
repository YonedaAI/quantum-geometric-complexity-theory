module

public import QGCT.Cycles.ProgramLines

/-!
# Visible literals and hidden choices in a shared Boolean program

A visible bit marks one of its two literals. A hidden bit triggers one of
two input vertices under the assignment. Every consistent trace is closed,
and every closed set obeying these triggers contains the whole trace.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

variable {p : ProgramOf (n+h) g} {out : Wire (n+h) g} {x : BitString n} {y : BitString h}

def literal (i : Fin n) (b : Bool) : Fin (n+n) :=
  if b then Fin.castAdd n i else Fin.natAdd n i

def dual (x : BitString n) : BitString (n+n) := Fin.append x (fun i => !x i)

def visible (z : BitString n) : Set (Fin n) := {i | z i=true}

@[simp] theorem dual_literal (x : BitString n) (i : Fin n) (b : Bool) :
    literal i b ∈ visible (dual x) ↔ b=x i := by
  cases b with
  | false =>
    change Fin.append x (fun i => !x i) (Fin.natAdd n i) = true ↔ false=x i
    rw [Fin.append_right]
    cases x i <;> decide
  | true =>
    change Fin.append x (fun i => !x i) (Fin.castAdd n i) = true ↔ true=x i
    rw [Fin.append_left,eq_comm]

def hidden (n h g : ℕ) (i : Fin h) (b : Bool) : Signal (n+h) g :=
  (.input (Fin.natAdd n i),b)

def system (p : ProgramOf (n+h) g) (out : Wire (n+h) g) :
    Gates (Fin (n+n)) (Signal (n+h) g) (Rule g) where
  marked w := {a | ∃ i : Fin n, w.1=Wire.input (Fin.castAdd h i) ∧ a=literal i w.2}
  head := result p
  premise r := uses (p.lines r.1) r.2
  proper := result_fresh p
  output := (out,true)

def traceSet (p : ProgramOf (n+h) g) (x : BitString n) (y : BitString h) :
    Set (Signal (n+h) g) :=
  {w | w.2=p.trace interpretation (Fin.append x y) w.1}

theorem trace_closed (p : ProgramOf (n+h) g) (out : Wire (n+h) g)
    (x : BitString n) (y : BitString h) :
    (system p out).Closed (visible (dual x)) (traceSet p x y) := by
  constructor
  · rintro ⟨w,b⟩ a hv ⟨i,he,ha⟩
    change w=Wire.input (Fin.castAdd h i) at he
    change a=literal i b at ha
    subst w a
    rw [dual_literal] at hv
    change b=Fin.append x y (Fin.castAdd h i)
    simpa using hv
  intro r hr
  apply pattern_eval
  exact fun j => hr (show ((p.lines r.1).wires j,arg (p.lines r.1) r.2 j)
    ∈ uses (p.lines r.1) r.2 from ⟨j,rfl⟩)

theorem trace_choice (p : ProgramOf (n+h) g) (x : BitString n) (y : BitString h)
    (i : Fin h) : hidden n h g i (y i)∈traceSet p x y := by
  change y i=Fin.append x y (Fin.natAdd n i)
  simp

theorem trace_minimal {A : Set (Signal (n+h) g)}
    (ha : (system p out).Closed (visible (dual x)) A)
    (hy : ∀ i, hidden n h g i (y i)∈A) (w : Wire (n+h) g) :
    (w,p.trace interpretation (Fin.append x y) w)∈A := by
  let v := p.trace interpretation (Fin.append x y)
  induction w using (measure level).wf.induction with
  | h w ih =>
    cases w with
    | input i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · change (Wire.input (Fin.castAdd h j), Fin.append x y (Fin.castAdd h j))∈A
        rw [Fin.append_left]
        exact ha.1 _ _ ((dual_literal x j _).mpr rfl) ⟨j,rfl,rfl⟩
      change (Wire.input (Fin.natAdd n j), Fin.append x y (Fin.natAdd n j))∈A
      rw [Fin.append_right]
      exact hy j
    | gate i =>
      let r := (i,observe (p.lines i) v)
      have hr : result p r = (Wire.gate i, v (.gate i)) :=
        Prod.ext rfl (pattern_eval p r (Fin.append x y) (arg_observe _ _))
      change (Wire.gate i, v (.gate i))∈A
      rw [← hr]
      apply ha.2 r
      rintro _ ⟨j,rfl⟩
      change ((p.lines i).wires j,arg (p.lines i) (observe (p.lines i) v) j)∈A
      rw [arg_observe]
      exact ih _ (line_earlier p i j)

theorem forced_eq (p : ProgramOf (n+h) g) (out : Wire (n+h) g)
    (x : BitString n) (y : BitString h) :
    Veto.forced (system p out) (hidden n h g) (visible (dual x)) y =
      traceSet p x y := by
  apply Set.Subset.antisymm
  · exact fun _ ht => ht _ (trace_closed p out x y) (trace_choice p x y)
  rintro ⟨w,b⟩ he A ha hy
  change b=p.trace interpretation (Fin.append x y) w at he
  subst b
  exact trace_minimal ha hy w

end Quantified

end Switching

end QGCT.Cycles
