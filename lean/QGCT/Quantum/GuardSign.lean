module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

/-!
# Signed gate formulas and their supports

Every Boolean gate in the De Morgan basis is a signed conjunction
of two literals or a single literal or constant. Substituting constants
and signed variables preserves this form. The supports record syntactic
operands even when a pair of literals refers to the same wire.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Guard

variable {W : Type*} [DecidableEq W]

def sign (b v : Bool) := if b then v else !v

inductive Atom (W : Type*) where
  | lit (w : W) (b : Bool)
  | fixed (b : Bool)

namespace Atom

def eval (x : W → Bool) : Atom W → Bool
  | .lit w b => sign b (x w)
  | .fixed b => b

def deps : Atom W → Finset W
  | .lit w _ => {w}
  | .fixed _ => ∅

def phase (b : Bool) : Atom W → Atom W
  | .lit w t => .lit w (sign b t)
  | .fixed t => .fixed (sign b t)

def subst (f : W → Atom W) : Atom W → Atom W
  | .lit w t => (f w).phase t
  | .fixed t => .fixed t

omit [DecidableEq W] in
lemma eval_phase (b : Bool) (a : Atom W) (x : W → Bool) :
    (a.phase b).eval x = sign b (a.eval x) := by
  rcases a with ⟨w,(_|_)⟩ | c <;> cases b <;> simp [eval,phase,sign]

omit [DecidableEq W] in
lemma eval_subst (f : W → Atom W) (a : Atom W) (x : W → Bool) :
    (a.subst f).eval x = a.eval (fun w => (f w).eval x) := by
  cases a <;> simp [subst,eval_phase,eval.eq_1,eval.eq_2]

omit [DecidableEq W] in
lemma deps_phase (b : Bool) (a : Atom W) : (a.phase b).deps = a.deps := by
  cases a <;> rfl

lemma deps_subst (f : W → Atom W) (a : Atom W) :
    (a.subst f).deps = a.deps.biUnion (fun w => (f w).deps) := by
  cases a <;> simp [subst,deps_phase,deps.eq_1,deps.eq_2]

omit [DecidableEq W] in
lemma congr_eval (a : Atom W) {x y : W → Bool} (h : ∀ w ∈ a.deps, x w = y w) :
    a.eval x = a.eval y := by
  cases a with
  | fixed => rfl
  | lit w b => exact congrArg (sign b) (h w (mem_singleton_self _))

end Atom

inductive Form (W : Type*) where
  | pass (a : Atom W)
  | pair (b : Bool) (p : W) (s : Bool) (q : W) (t : Bool)

namespace Form

def binary : Form W → Bool
  | .pass _ => false
  | .pair .. => true

def eval (x : W → Bool) : Form W → Bool
  | .pass a => a.eval x
  | .pair b p s q t => sign b (sign s (x p) && sign t (x q))

def deps : Form W → Finset W
  | .pass a => a.deps
  | .pair _ p _ q _ => {p,q}

def join (b : Bool) : Atom W → Atom W → Form W
  | .fixed false, _ => .pass (.fixed (!b))
  | .fixed true, a => .pass (a.phase b)
  | .lit _ _, .fixed false => .pass (.fixed (!b))
  | .lit p s, .fixed true => .pass ((Atom.lit p s).phase b)
  | .lit p s, .lit q t => .pair b p s q t

def subst (f : W → Atom W) : Form W → Form W
  | .pass a => .pass (a.subst f)
  | .pair b p s q t => join b ((f p).phase s) ((f q).phase t)

omit [DecidableEq W] in
lemma eval_join (b : Bool) (a d : Atom W) (x : W → Bool) :
    (join b a d).eval x = sign b (a.eval x && d.eval x) := by
  rcases a with ⟨p,s⟩ | (_|_) <;> rcases d with ⟨q,t⟩ | (_|_) <;>
    simp [join,eval,Atom.eval_phase,Atom.eval.eq_1,Atom.eval.eq_2,sign]

lemma deps_join (b : Bool) (a d : Atom W) :
    (join b a d).deps ⊆ a.deps ∪ d.deps := by
  rcases a with ⟨p,s⟩ | (_|_) <;> rcases d with ⟨q,t⟩ | (_|_) <;>
    simp [join,deps,Atom.deps_phase,Atom.deps.eq_1,Atom.deps.eq_2]

omit [DecidableEq W] in
lemma eval_subst (f : W → Atom W) (a : Form W) (x : W → Bool) :
    (a.subst f).eval x = a.eval (fun w => (f w).eval x) := by
  cases a <;> simp [subst,eval_join,eval.eq_1,eval.eq_2,Atom.eval_phase,Atom.eval_subst]

lemma deps_subst (f : W → Atom W) (a : Form W) :
    (a.subst f).deps ⊆ a.deps.biUnion (fun w => (f w).deps) := by
  cases a with
  | pass a => exact (a.deps_subst f).le
  | pair b p s q t => simpa [subst,deps.eq_2,Atom.deps_phase,biUnion_insert] using
      (deps_join b ((f p).phase s) ((f q).phase t))

lemma card_deps (a : Form W) : a.deps.card ≤ 2 := by
  rcases a with (⟨p,s⟩ | c) | ⟨b,p,s,q,t⟩
  · simp [deps,Atom.deps]
  · simp [deps,Atom.deps]
  exact card_le_two

lemma congr_eval (a : Form W) {x y : W → Bool} (h : ∀ w ∈ a.deps, x w = y w) :
    a.eval x = a.eval y := by
  cases a with
  | pass a => exact a.congr_eval h
  | pair b p s q t =>
    rw [eval,eval,h p (mem_insert_self _ _),h q (mem_insert_of_mem (mem_singleton_self _))]

omit [DecidableEq W] in
lemma thin_subst {a : Form W} (ha : a.binary ≠ true) (f : W → Atom W) :
    (a.subst f).binary ≠ true := by
  cases a with
  | pass => simp [subst,binary]
  | pair => exact (ha rfl).elim

lemma loses_pair {a : Form W} {p : W} (hp : p ∈ a.deps)
    {f : W → Atom W} {c : Bool} (hf : f p = .fixed c) :
    (a.subst f).binary ≠ true := by
  cases a with
  | pass b => simp [subst,binary]
  | pair b u s v t =>
    simp only [deps,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [subst,hf,Atom.phase]
      cases sign s c <;> simp [join,binary]
    rw [subst,hf,Atom.phase]
    rcases (f u).phase s with ⟨w,e⟩ | (_|_) <;> cases sign t c <;> simp [join,binary]

lemma force {a : Form W} (h : a.binary = true) {p : W} (hp : p ∈ a.deps) :
    ∃ b c, ∀ f : W → Atom W, f p = .fixed b → a.subst f = .pass (.fixed c) := by
  cases a with
  | pass => cases h
  | pair d u s v t =>
    simp only [deps,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨!s,!d,fun f hf => ?_⟩
      rw [subst,hf,Atom.phase,show sign s (!s) = false by cases s <;> rfl]
      rfl
    refine ⟨!t,!d,fun f hf => ?_⟩
    rw [subst,hf,Atom.phase,show sign t (!t) = false by cases t <;> rfl]
    rcases (f u).phase s with ⟨w,e⟩ | (_|_) <;> cases d <;> rfl

end Form

end QGCT.Quantum.Guard
