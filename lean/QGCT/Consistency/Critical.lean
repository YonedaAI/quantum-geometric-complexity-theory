module

public import QGCT.Consistency.Nonuniform
public import CslibFrontier.Computability.Circuit.CriticalPath

/-!
# A critical-path bound on an arbitrary subset of input variables

The fan-in argument of Fan, Li and Yang, Lemma 7.4, applies to any
chosen input coordinates. Other inputs may be isolated. We charge
one unit for each actual gate, one per chosen input and one more
at each of their critical endpoints. Every terminal gate is charged
to the output. No normalization of the unused input variables is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


open Function

variable {g : BooleanFunction n} {i l : Fin n} {s : Finset (Fin n)}

def Exposes (g : BooleanFunction n) (i l : Fin n) :=
  ∃ (w : BitString n) (e : Bool), ∀ a b : Bool, g (update (update w i a) l b) = (a ^^ b ^^ e)

theorem Exposes.swap (h : Exposes g i l) (hi : i ≠ l) : Exposes g l i := by
  obtain ⟨w,e,h⟩ := h
  refine ⟨w,e,fun a b => ?_⟩
  rw [update_comm hi.symm, h, Bool.xor_comm b a]

private theorem impossible (op : Boolean.Op) (k : Fin (signature.Arity op))
    (F A B : Bool → Bool) (e : Bool)
    (h : ∀ a b : Bool, F (interpretation op (fun i => if i = k then A a else B b)) =
      (a ^^ b ^^ e)) : False := by
  have h₁ := h false false
  have h₂ := h false true
  have h₃ := h true false
  have h₄ := h true true
  clear h
  cases op with
  | const => exact k.elim0
  | not =>
    have hk : k = 0 := Subsingleton.elim _ _
    simp [hk,interpretation] at h₁ h₂
    grind
  | and =>
    have hk : k = 0 ∨ k = 1 := by exact (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k
    rcases hk with rfl | rfl <;> cases hA : A false <;> cases hB : B false <;> cases hC : A true <;> cases hD : B true <;> cases e <;>
      simp_all [interpretation]
  | or =>
    have hk : k = 0 ∨ k = 1 := by exact (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k
    rcases hk with rfl | rfl <;> cases hA : A false <;> cases hB : B false <;> cases hC : A true <;> cases hD : B true <;> cases e <;>
      simp_all [interpretation]

theorem disjoint (c : Circuit signature n 1) (hc : c.NoDeadGates)
    (he : ∀ w, g w = c.eval interpretation w 0)
    (hi : i ≠ l) (hp : Exposes g i l) :
    Disjoint (c.criticalPath i).toFinset (c.criticalPath l).toFinset := by
  by_contra hx
  obtain ⟨w,e,hw⟩ := hp
  obtain ⟨G,k,_,_,_,_,_,_,hb⟩ :=
    c.exists_bottleneck_of_not_disjoint_criticalPath c.fanInAtMost_two hc hi hx
  obtain ⟨F,A,B,h⟩ := hb interpretation w
  apply impossible (c.program.lines G).op k F A B e
  exact fun a b => (h a b).2.symm.trans ((he _).symm.trans (hw a b))

theorem essential (c : Circuit signature n 1)
    (he : ∀ w, g w = c.eval interpretation w 0)
    (hi : i ≠ l) (hp : Exposes g i l)
    (hn : c.outDeg (.input i) = 0) : Wire.input i ∈ c.outputsFinset := by
  by_contra hx
  obtain ⟨w,e,hw⟩ := hp
  have hh (a : Bool) := hw a false
  simp only [he, update_comm hi, c.eval_update_of_outDeg_input_eq_zero interpretation hn hx] at hh
  have := hh false
  have := hh true
  cases e <;> simp_all

end Window

end Locks

end QGCT.Consistency
