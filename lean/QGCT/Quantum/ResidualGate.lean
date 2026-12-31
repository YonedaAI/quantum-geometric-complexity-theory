module

public import QGCT.Quantum.ResidualSurcharge

/-!
# Keeping every inversion as an explicit paid gate

The strong budget counts ordinary binary gates and explicit
negations. Only a positive wire or a constant is free. This
distinction is needed when two readers of a variable meet again.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

variable {W : Type*}

/-- b is the controlling input and output. -/
def merge (b : Bool) (p w : W) : Form W := .pair (!b) p (!b) w (!b)

def operation (b x y : Bool) : Bool := if b then x || y else x && y

lemma merge_eval (b : Bool) (p w : W) (x : W → Bool) :
    (merge b p w).eval x = operation b (x p) (x w) := by
  cases b <;> simp [merge,Form.eval,sign,operation]

lemma merge_comm (b x y : Bool) : operation b x y = operation b y x := by
  cases b <;> simp [operation,Bool.or_comm,Bool.and_comm]

lemma merge_forces (b x : Bool) : operation b b x = b := by cases b <;> rfl

lemma merge_passes (b x : Bool) : operation b (!b) x = x := by cases b <;> simp [operation]

lemma merge_both (b x : Bool) : operation b x x = x := by cases b <;> simp [operation]

lemma merge_deps [DecidableEq W] (b : Bool) (p w : W) :
    (merge b p w).deps = {p,w} := rfl

inductive Ordinary : Form W → Prop where
  | pass (a : Atom W) : Ordinary (.pass a)
  | pair (b : Bool) (p w : W) : Ordinary (merge b p w)

inductive Light : Form W → Prop where
  | fixed (b : Bool) : Light (.pass (.fixed b))
  | relay (p : W) : Light (.pass (.lit p true))

lemma Light.thin {f : Form W} (h : Light f) : f.binary = false := by cases h <;> rfl

lemma Light.ordinary {f : Form W} (h : Light f) : Ordinary f := by cases h <;> exact .pass _

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

def standard (D : Frame C A π) : Prop :=
  ∀ g, Ordinary (D.form g)

def aligned (D : Frame C A π) : Prop :=
  ∀ g, D.context g ⊆ A

def mass (D : Frame C A π) :=
  D.live.filter fun g => ¬ Light (D.form g)

def waste (D : Frame C A π) := D.live \ D.mass

lemma binary_mass (D : Frame C A π) : D.binary ⊆ D.mass :=
  fun _ h => mem_filter.mpr ⟨D.binary_subset h,fun ht => Bool.false_ne_true
    (ht.thin.symm.trans (D.mem_binary.mp h))⟩

lemma mass_live (D : Frame C A π) : D.mass ⊆ D.live := filter_subset _ _

lemma waste_light (h : g ∈ D.waste) : Light (D.form g) :=
  by_contra fun hn => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hn⟩)

lemma waste_thin (D : Frame C A π) : D.waste ⊆ D.thin :=
  fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun e => (mem_sdiff.mp h).2 (D.binary_mass e)⟩

lemma waste_card (D : Frame C A π) :
    D.waste.card + D.mass.card = D.live.card :=
  card_sdiff_add_card_eq_card D.mass_live

lemma shape (hs : D.standard) (hg : g ∈ D.mass) :
    (∃ w, D.form g = .pass (.lit w false)) ∨ ∃ b p w, D.form g = merge b p w := by
  have hn := (mem_filter.mp hg).2
  have := hs g
  cases e : D.form g with
  | pass a =>
    rw [e] at hn
    rcases a with ⟨w,(_|_)⟩|b
    · exact Or.inl ⟨w,rfl⟩
    · exact (hn (.relay _)).elim
    exact (hn (.fixed _)).elim
  | pair =>
    rw [e] at this
    cases this with
    | pair b p w => exact Or.inr ⟨b,_,_,rfl⟩

def start (A : Finset (Fin n)) (g : Fin C.size) (ho : C.outputs 0 = .gate g) :=
  ofChart (Guard.initial A g ho) (fun _ => True)

lemma start_standard (ho : C.outputs 0 = .gate g) : (start A g ho).standard := by
  intro q
  change Ordinary (primitive (C.program.lines q).op (C.program.lines q).wires)
  generalize (C.program.lines q).wires = v
  generalize (C.program.lines q).op = op at v ⊢
  cases op with
  | const | not => exact .pass _
  | and => exact .pair false _ _
  | or => exact .pair true _ _

end Frame

end QGCT.Quantum.Residual
