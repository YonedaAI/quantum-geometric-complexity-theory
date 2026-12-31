module

public import QGCT.Gap.ArcClean

/-!
# Witnessing a target inside a pure pool

On the input supported exactly on a target A, a pure
negative term can be false only when its support is A itself.
A new target computed in a pure pool therefore has its
positive counterpart available for negation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc.Products

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {F : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {i j : Fin n}
  {G : SimpleGraph (Fin n)}

open SimpleGraph

variable {g : BooleanFunction n}

def onSet (A : Finset (Fin n)) : BitString n := fun i => decide (i ∈ A)

theorem on_true (A : Finset (Fin n)) : positive A (onSet A) = true := by
  simp [positive,onSet]

theorem on_false (A : Finset (Fin n)) : term A (onSet A) = false := by
  simp [term,on_true]

theorem off_false (ha : A.Nonempty) : positive A (fun _ => false) = false := by
  obtain ⟨i,hi⟩ := ha
  simp [positive]
  exact ⟨i,hi⟩

theorem off_true (ha : A.Nonempty) : term A (fun _ => false) = true := by
  simp [term,off_false ha]

theorem pos_injective (n : ℕ) : Function.Injective (positive (n:=n)) := by
  intro A B he
  apply distinct n
  funext x
  exact congrArg Bool.not (congrFun he x)

namespace Clutter

variable (h : Clutter F)
include h

theorem witness (ha : A ∈ F) (pf : Clean F f) (hn : f (onSet A) = false)
    (hb : f (fun _ => false) = true ∨ f (test n).base = false) : f = term A := by
  obtain ⟨B,⟨C,hc,he⟩,rfl⟩ := pf.neg (by
    rcases hb with hz|hz
    · cases et : f (test n).base with
      | false => rfl
      | true =>
        obtain ⟨B,hh,rfl⟩ := pf.pos et
        rw [off_false hh] at hz
        contradiction
    exact hz)
  have hs : B ⊆ A := by
    intro i hi
    have hv : positive B (onSet A) = true := by simpa [term] using hn
    exact of_decide_eq_true (decide_eq_true_iff.mp hv i hi)
  have hh := h.minimal C hc A ha (he.trans hs)
  exact congrArg term (Subset.antisymm hs (hh ▸ he))

theorem witness_and (ha : A ∈ F) (pf : Clean F f) (pg : Clean F g)
    (he : (fun x => f x && g x) = term A) : f = term A ∨ g = term A := by
  have ht := (congrFun he (fun _ => false)).trans (off_true (h.live A ha))
  have hf := (congrFun he (onSet A)).trans (on_false A)
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp ht
  rcases Bool.and_eq_false_iff.mp hf with hx|hx
  · exact .inl (h.witness ha pf hx (.inl hu))
  exact .inr (h.witness ha pg hx (.inl hv))

theorem witness_or (ha : A ∈ F) (pf : Clean F f)
    (he : (fun x => f x || g x) = term A) : f = term A := by
  have ht : (f (test n).base || g (test n).base) = false :=
    (congrFun he _).trans (by simp [test,term,positive])
  have hf := (congrFun he (onSet A)).trans (on_false A)
  exact h.witness ha pf (Bool.or_eq_false_iff.mp hf).1 (.inr (Bool.or_eq_false_iff.mp ht).1)

theorem witness_gate (ha : A ∈ F) (hp : ∀ f ∈ S, Clean F f) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S)
    (he : applyGate o v = term A) : term A ∈ S ∨ positive A ∈ S := by
  cases o with
  | const b =>
    have hx : b = true := (congrFun he (fun _ => false)).trans (off_true (h.live A ha))
    have hy : b = false := (congrFun he (onSet A)).trans (on_false A)
    exact Bool.false_ne_true (hy.symm.trans hx) |>.elim
  | not =>
    right
    have hh : v 0 = positive A := by
      funext z
      have hu : (!(v 0 z)) = !(positive A z) := congrFun he z
      simpa using congrArg Bool.not hu
    exact hh ▸ hv 0
  | and =>
    left
    rcases h.witness_and ha (hp _ (hv 0)) (hp _ (hv 1)) he with hu|hu
    · exact hu ▸ hv 0
    exact hu ▸ hv 1
  | or =>
    left
    have hu := h.witness_or (g:=v 1) ha (hp _ (hv 0)) he
    exact hu ▸ hv 0

end Clutter

end QGCT.Gap.Library.Arc.Products
