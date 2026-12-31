module

public import QGCT.Quantum.EchoCheck

/-!
# Recombining coherent pieces of rejecting records
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {u v : Site C} {A : Finset (Site C)}

def select (C : Circuit signature n 1) (A : Finset (Site C)) (x y : BitString n) (v : Site C) :=
  if v ∈ A then value C x v else value C y v

def splitAt (C : Circuit signature n 1) (A : Finset (Site C)) :=
  univ.filter fun i => raw C i ∈ A

namespace Coherent

variable (p : Coherent C A x y)
include p

lemma swap : Coherent C A y x := fun _ h _ h' h₁ h₂ => p _ h _ h' h₁.symm h₂.symm

lemma copied (h : source C u = source C v) : select C A x y u = select C A x y v := by
  by_cases he : value C x u = value C y u
  · have he' : value C x v = value C y v := by rw [value,value,← h];exact he
    simp only [select,he,he',ite_self]
    rw [value,value,h]
  simp only [select,p.whole h he,value,h]

lemma uniform (g : Fin C.size) :
    ∃ z, ∀ v ∈ ports C g, select C A x y v = value C z v := by
  by_cases h : ∃ u ∈ ports C g, u ∈ A ∧ value C x u ≠ value C y u
  · obtain ⟨u,hu,hA,hd⟩ := h
    refine ⟨x,?_⟩
    intro v hv
    by_cases hn : value C x v = value C y v
    · simp [select,hn]
    exact ite_eq_left (p _ hA _ (clique hv hu) hd hn)
  refine ⟨y,?_⟩
  intro v hv
  unfold select
  split
  · rename_i ha
    exact by_contra fun hn => h ⟨v,hv,ha,hn⟩
  rfl

lemma trace (w : Wire n C.size) :
    C.program.trace interpretation (mix (splitAt C A) x y) w = select C A x y (.inl w) := by
  induction w using WellFounded.induction (measure Wire.rank).wf with
  | h w ih =>
    cases w with
    | input i =>
      change mix (splitAt C A) x y i = if raw C i ∈ A then x i else y i
      simp [mix,splitAt]
    | gate g =>
      obtain ⟨z,hz⟩ := p.uniform g
      rw [hz _ (ports_iff.mpr rfl)]
      change C.program.eval interpretation _ g = C.program.eval interpretation z g
      rw [← C.program.lines_eval,← C.program.lines_eval]
      unfold Line.eval
      congr 1
      funext j
      let v : Site C := .inr ⟨g,j⟩
      have hc : source C (.inl ((C.program.lines g).wires j)) = source C v := rfl
      exact (ih _ (C.program.rank_lt_of_lines_eq g rfl j)).trans
        ((p.copied hc).trans (hz v (ports_iff.mpr rfl)))

lemma reject {f : BooleanFunction n} (hc : C.Computes interpretation (single f))
    (hx : f x = false) (hy : f y = false) :
    f (mix (splitAt C A) x y) = false := by
  have op (z) : C.program.trace interpretation z (C.outputs 0) = f z := congrFun (hc z) 0
  rw [← op,p.trace,select]
  change (if _ then C.program.trace interpretation x (C.outputs 0)
    else C.program.trace interpretation y (C.outputs 0)) = false
  simp [op,hx,hy]

end Coherent

end QGCT.Quantum.Echo
