module

public import QGCT.Quantum.GuardSign
public import QGCT.Quantum.ScopeReadout
public import QGCT.Quantum.ScopeContext

/-!
# Locally valid explanations for all original gate values

Each formula refers only to surviving wires. Its value agrees with
the original trace when its own small local assignment is satisfied.
A removed gate still has its own explanation as a signed wire or a
constant. There is no global promise about Hamiltonicity after all of
the assignments have been imposed.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}

structure Chart (C : Circuit signature n 1) (A : Finset (Fin n)) where
  active : Finset (Fin n)
  sub : active ⊆ A
  live : Finset (Fin C.size)
  out : Fin C.size
  output : C.outputs 0 = .gate out
  keep : out ∈ live
  z : BitString n
  context : Fin C.size → Finset (Fin n)
  free : ∀ g, Disjoint (context g) active
  form : Fin C.size → Form (Wire n C.size)
  prior : ∀ g p, Wire.gate p ∈ (form g).deps → p ∈ live ∧ p < g
  hard : ∀ g, (form g).binary = true → g ∈ live
  explain : ∀ g x, Fixed x z (context g) →
    (form g).eval (traceAt C x) = traceAt C x (.gate g)

def primitive {W : Type*} (op : Op) (v : Fin (signature.Arity op) → W) : Form W :=
  match op with
  | .const b => .pass (.fixed b)
  | .not => .pass (.lit (v 0) false)
  | .and => .pair true (v 0) true (v 1) true
  | .or => .pair false (v 0) false (v 1) false

lemma primitive_eval {W : Type*} (op : Op) (v : Fin (signature.Arity op) → W)
    (x : W → Bool) : (primitive op v).eval x = interpretation op (fun a => x (v a)) := by
  cases op <;> simp [primitive,Form.eval,Atom.eval,sign,interpretation]

lemma primitive_deps {W : Type*} [DecidableEq W] (op : Op) (v : Fin (signature.Arity op) → W)
    {w : W} (h : w ∈ (primitive op v).deps) : ∃ a, v a = w := by
  cases op with
  | const b => simp [primitive,Form.deps,Atom.deps] at h
  | not => exact ⟨0,(mem_singleton.mp h).symm⟩
  | and | or =>
    simp only [primitive,Form.deps,mem_insert,mem_singleton] at h
    rcases h with h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩

def initial (A : Finset (Fin n)) (o : Fin C.size) (ho : C.outputs 0 = .gate o) : Chart C A where
  active := A
  sub := le_rfl
  live := univ
  out := o
  output := ho
  keep := mem_univ _
  z := fun _ => false
  context := fun _ => ∅
  free := fun _ => disjoint_empty_left _
  form g := primitive (C.program.lines g).op (C.program.lines g).wires
  prior g p h := by
    obtain ⟨a,ha⟩ := primitive_deps _ _ h
    exact ⟨mem_univ _,C.program.lt_of_lines_wires_eq_gate _ _ _ ha⟩
  hard := fun _ _ => mem_univ _
  explain g x _ := by
    rw [primitive_eval]
    exact (C.program.trace_gate interpretation x g).symm

namespace Chart

variable (D : Chart C A)

def binary := univ.filter fun g => (D.form g).binary = true

def thin := D.live \ D.binary

def Bound (P : ℕ) : Prop := ∀ g, (D.context g).card ≤ P

def readers (w : Wire n C.size) := D.live.filter fun g => w ∈ (D.form g).deps

def support (w : Wire n C.size) : Prop := ∀ g, w = .gate g → g ∈ D.live

lemma binary_subset : D.binary ⊆ D.live :=
  fun g hg => D.hard g (mem_filter.mp hg).2

lemma thin_card : D.thin.card + D.binary.card = D.live.card :=
  card_sdiff_add_card_eq_card D.binary_subset

lemma live_le : D.live.card ≤ C.size := by simpa using card_le_univ D.live

lemma mem_binary {g : Fin C.size} : g ∈ D.binary ↔ (D.form g).binary = true := by
  simp [binary]

lemma changed {g : Fin C.size} {x y : BitString n}
    (hx : Fixed x D.z (D.context g)) (hy : Fixed y D.z (D.context g))
    (hne : traceAt C x (.gate g) ≠ traceAt C y (.gate g)) :
    ∃ w ∈ (D.form g).deps, traceAt C x w ≠ traceAt C y w := by
  by_contra! h
  exact hne ((D.explain _ _ hx).symm.trans (((D.form g).congr_eval h).trans (D.explain _ _ hy)))

end Chart

end QGCT.Quantum.Guard
