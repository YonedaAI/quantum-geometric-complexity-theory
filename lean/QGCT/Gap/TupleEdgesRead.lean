module

public import QGCT.Gap.TupleEdgesPort

/-!
# Recovering the original input from its two endpoints
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Edges

variable {g G : ℕ}

variable {P : Scheme g G} {u v : BitString (arity g d)} {i j : Fin G}


def endpoint (P : Scheme g G) (v : BitString (arity g d)) (b : Bool) :=
  vertex P (group P (tag v) b) (part v b false) (part v b true)

theorem both (h : ∀ b, endpoint P v b u = true) : u = v := by
  have hm (b) := vertex_true.mp (h b)
  have ht : tag v = tag u := same (P:=P) (fun b => by
    obtain ⟨a,ha,_⟩ := hm b
    exact ⟨a,ha.symm⟩)
  apply join ht.symm
  intro b c
  obtain ⟨a,ha,h₁,h₂⟩ := hm b
  rw [ht] at ha
  obtain rfl := identify _ _ ha
  cases c
  · exact h₁
  exact h₂

theorem reflect (P : Scheme g G) (v : BitString (arity g d)) :
    (fun x => decide (x=v)) =
      fun x => endpoint P v false x && endpoint P v true x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro rfl
    exact ⟨vertex_true.mpr ⟨false,rfl,rfl,rfl⟩,vertex_true.mpr ⟨true,rfl,rfl,rfl⟩⟩
  exact fun h => both (P:=P) (fun b => by cases b; exact h.1; exact h.2)

abbrev Vertices (G d : ℕ) := Fin G × BitString d × BitString d

def corners (P : Scheme g G) (d : ℕ) : Pool (arity g d) :=
  Set.range fun e : Vertices G d => vertex P e.1 e.2.1 e.2.2

def axes (P : Scheme g G) (d : ℕ) : Pool (arity g d) :=
  Set.range fun e : Fin G × Bool × BitString d => axis P e.1 e.2.1 e.2.2

theorem terminals (P : Scheme g G) {U : Pool (arity g d)} (hu : corners P d ⊆ U) :
    Synthesis interpretation U (library (arity g d)) (2^(arity g d)) := by
  let a := fun v : BitString (arity g d) => fun x => decide (x=v)
  have hv (v) : Synthesis interpretation U {a v} 1 := by
    have hm (b) : endpoint P v b ∈ U :=
      hu ⟨(group P (tag v) b,part v b false,part v b true),rfl⟩
    unfold a
    rw [reflect P]
    exact (Synthesis.of_mem (hm false)).and (Synthesis.of_mem (hm true))
  simpa [a,library,rows] using Synthesis.family a (fun _ => 1) hv

theorem vertices (P : Scheme g G) {U : Pool (arity g d)} (hu : axes P d ⊆ U) :
    Synthesis interpretation U (corners P d) (G*(2^d*2^d)) := by
  let a := fun e : Vertices G d => vertex P e.1 e.2.1 e.2.2
  have hv (e) : Synthesis interpretation U {a e} 1 := by
    have hm (c) (w : BitString d) : axis P e.1 c w ∈ U := hu ⟨(e.1,c,w),rfl⟩
    exact (Synthesis.of_mem (hm false e.2.1)).and (Synthesis.of_mem (hm true e.2.2))
  simpa [a,corners,Vertices,rows] using Synthesis.family a (fun _ => 1) hv

end Edges

end Cells

end QGCT.Gap.Tuple