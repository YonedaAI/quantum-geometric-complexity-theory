module

public import QGCT.Quantum.GuardActivation

/-!
# Local gate explanations with inactive change certificates

A live gate has a binary or unary explanation on the promise.
An inactive gate may represent an arbitrarily complicated computation.
Only the set of live or raw signals that witness a change of its
original value has to remain small. This permits discarding a dead
binary gate while reasoning about further changes of the original input.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

variable {n k K P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop}

structure Frame (C : Circuit signature n 1) (A : Finset (Fin n))
    (π : BitString n → Prop) where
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
  explain : ∀ g ∈ live, ∀ x, π x → Fixed x z (context g) →
    (form g).eval (traceAt C x) = traceAt C x (.gate g)
  cause : Fin C.size → Finset (Wire n C.size)
  earlier : ∀ g p, Wire.gate p ∈ cause g → p ∈ live ∧ p < g
  covers : ∀ g, (form g).deps ⊆ cause g
  inactive : ∀ g ∉ live, ∀ x y, π x → π y → Varies x y active → Fixed x z (context g) →
    traceAt C x (.gate g) ≠ traceAt C y (.gate g) →
      ∃ w ∈ cause g, traceAt C x w ≠ traceAt C y w

namespace Frame

variable (D : Frame C A π)

def bounded (K : ℕ) : Prop := ∀ g, (D.cause g).card ≤ K

def ofChart (E : Chart C A) (π : BitString n → Prop) : Frame C A π where
  active := E.active
  sub := E.sub
  live := E.live
  out := E.out
  output := E.output
  keep := E.keep
  z := E.z
  context := E.context
  free := E.free
  form := E.form
  prior := E.prior
  hard := E.hard
  explain g _ x _ := E.explain g x
  cause g := (E.form g).deps
  earlier := E.prior
  covers _ := le_rfl
  inactive _ _ _ _ _ _ hv hx := E.changed hx (E.fixed_other hv hx)

lemma bounded_ofChart (E : Chart C A) (π : BitString n → Prop) :
    (ofChart E π).bounded 2 := fun _ => Form.card_deps _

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

lemma fixed_other {g : Fin C.size} {x y : BitString n}
    (hv : Varies x y D.active) (h : Fixed x D.z (D.context g)) :
    Fixed y D.z (D.context g) := by
  intro i hi
  exact (hv i (disjoint_left.mp (D.free g) hi)).symm.trans (h _ hi)

lemma changed {g : Fin C.size} {x y : BitString n} (px : π x) (py : π y)
    (hv : Varies x y D.active) (hx : Fixed x D.z (D.context g))
    (hne : traceAt C x (.gate g) ≠ traceAt C y (.gate g)) :
    ∃ w ∈ D.cause g, traceAt C x w ≠ traceAt C y w := by
  by_cases hg : g ∈ D.live
  · by_contra! h
    exact hne ((D.explain _ hg _ px hx).symm.trans (((D.form g).congr_eval (fun w hw => h w (D.covers _ hw))).trans
      (D.explain _ hg _ py (D.fixed_other hv hx))))
  exact D.inactive _ hg _ _ px py hv hx hne

end Frame

end QGCT.Quantum.Residual
