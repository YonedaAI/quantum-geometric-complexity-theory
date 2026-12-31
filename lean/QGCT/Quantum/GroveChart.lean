module

public import QGCT.Quantum.BasinRatio

/-!
# Initial charts with a variable bound on local pins

Use a bound that can grow with the number of parallel rounds. A
fixed-argument payment needs no auxiliary conditional branches when
its alias is already correct everywhere on its own subcube.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g : Fin C.size} {w : Wire n C.size}
  {x : BitString n}

open QGCT.Quantum.Guard QGCT.Quantum.Localize

variable {H : Finset (Fin C.size)} {z : BitString n} {T : Finset (Fin n)}

variable {k : ℕ}

def Limited (k : ℕ) (C : Circuit signature n 1) (z : BitString n) (T : Finset (Fin n))
    (g : Fin C.size) : Prop :=
  ∃ P ⊆ T, P.card ≤ k ∧
    ((∃ b, ∀ x, Scope.Fixed x z P → traceAt C x (.gate g) = b) ∨
      ∃ w : Wire n C.size, w.rank ≤ g.val ∧
        ∀ x, Scope.Fixed x z P → traceAt C x (.gate g) = traceAt C x w)

private lemma primitive_binary {op : Op}
    (v : Fin (signature.Arity op) → Wire n C.size)
    (h : (primitive op v).binary = true) : 2 ≤ signature.Arity op := by
  cases op <;> simp [primitive,Form.binary] at h <;> decide

private lemma certificate (h : ∀ g ∉ H, Limited k C z T g) (g : Fin C.size) :
    ∃ (P : Finset (Fin n)) (F : Form (Wire n C.size)),
      P ⊆ T ∧ P.card ≤ k ∧ (F.binary = true → g ∈ H ∧ Binary C g) ∧
        (∀ l, Wire.gate l ∈ F.deps → l < g) ∧
        ∀ x, Scope.Fixed x z P → F.eval (traceAt C x) = traceAt C x (.gate g) := by
  by_cases hg : g ∈ H
  · refine ⟨∅,primitive (C.program.lines g).op (C.program.lines g).wires,
      empty_subset _,Nat.zero_le _,fun h => ⟨hg,primitive_binary (C:=C) _ h⟩,?_,?_⟩
    · intro l hl
      obtain ⟨a,ha⟩ := primitive_deps _ _ hl
      exact C.program.lt_of_lines_wires_eq_gate _ _ _ ha
    intro x _
    rw [primitive_eval]
    exact (C.program.trace_gate _ _ g).symm
  obtain ⟨P,hP,hc,hs⟩ := h g hg
  rcases hs with ⟨b,hb⟩ | ⟨w,hw,he⟩
  · exact ⟨P,.pass (.fixed b),hP,hc,by simp [Form.binary],by simp [Form.deps,Atom.deps],
      fun x hx => (hb x hx).symm⟩
  refine ⟨P,.pass (.lit w true),hP,hc,by simp [Form.binary],?_,fun x hx => (he x hx).symm⟩
  intro l hl
  rw [← mem_singleton.mp hl] at hw
  exact hw

theorem chart (h : ∀ g ∉ H, Limited k C z T g) (o : Fin C.size) (ho : C.outputs 0 = .gate o)
    (E : Finset (Fin n)) :
    ∃ D : Chart C E, D.Bound k ∧ D.active = E \ T ∧ (∀ g ∈ D.binary, g ∈ H ∧ Binary C g) := by
  choose P F hp hc hh ht he using certificate h
  let D : Chart C E := {
    active := E \ T
    sub := sdiff_subset
    live := univ
    out := o
    output := ho
    keep := mem_univ _
    z := z
    context := P
    free := fun g => disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (hp g hi)
    form := F
    prior := fun g l h => ⟨mem_univ _,ht g l h⟩
    hard := fun _ _ => mem_univ _
    explain := he }
  exact ⟨D,hc,rfl,fun _ hg => hh _ (D.mem_binary.mp hg)⟩


end QGCT.Quantum.Grove
