module

public import QGCT.Quantum.LocalizeAliases

/-!
# From local savings to a chart of bounded pin sets

The expanded circuit is exact on all assignments. Outside the
unpaid original positions every gate already has a certificate
with at most six pins. The initial three-charge balance therefore
retains one extra gate for every gain in the packing.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g : Fin C.size} {w : Wire n C.size}
  {x : BitString n}

open QGCT.Quantum.Guard

variable {H : Finset (Fin C.size)} {z : BitString n} {T : Finset (Fin n)}

private lemma primitive_binary {op : Op}
    (v : Fin (signature.Arity op) → Wire n C.size)
    (h : (primitive op v).binary = true) : 2 ≤ signature.Arity op := by
  cases op <;> simp [primitive,Form.binary] at h <;> decide

private lemma certificate (h : ∀ g ∉ H, Simple C z T g) (g : Fin C.size) :
    ∃ (P : Finset (Fin n)) (F : Form (Wire n C.size)),
      P ⊆ T ∧ P.card ≤ 6 ∧ (F.binary = true → g ∈ H ∧ Binary C g) ∧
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

theorem to_chart_tight (h : ∀ g ∉ H, Simple C z T g) (o : Fin C.size) (ho : C.outputs 0 = .gate o)
    (E : Finset (Fin n)) :
    ∃ D : Chart C E, D.Bound 6 ∧ D.active = E \ T ∧ (∀ g ∈ D.binary, g ∈ H ∧ Binary C g) := by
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

theorem to_chart (h : ∀ g ∉ H, Simple C z T g) (o : Fin C.size) (ho : C.outputs 0 = .gate o)
    (E : Finset (Fin n)) :
    ∃ D : Chart C E, D.Bound 6 ∧ D.active = E \ T ∧ D.binary ⊆ H := by
  obtain ⟨D,h₁,h₂,h₃⟩ := to_chart_tight h o ho E
  exact ⟨D,h₁,h₂,fun _ hg => (h₃ _ hg).1⟩

theorem Assignment.chart (M : Assignment A) (h : Pack A)
    (o : Fin C.size) (ho : C.outputs 0 = .gate o) :
    ∃ D : Chart M.circuit E, D.Bound 6 ∧
      D.binary.card + 3*E.card + A.card ≤ C.size + 3*D.active.card := by
  have he : M.circuit.outputs 0 = .gate (addr o 11) := by
    change lift (C.outputs 0) = _
    rw [ho];rfl
  obtain ⟨D,hd,ha,hb⟩ := to_chart (C:=M.circuit) M.all_simple _ he E
  have hu : used A ⊆ E := biUnion_subset.mpr fun p _ => p.label_sub
  have hc : D.binary.card ≤ (spent A)ᶜ.card := (card_le_card hb).trans card_image_le
  have hh := card_add_card_compl (spent A)
  rw [Fintype.card_fin] at hh
  have := h.bounds
  have := card_sdiff_add_card_eq_card hu
  exact ⟨D,hd,by rw [ha];omega⟩

end QGCT.Quantum.Localize
