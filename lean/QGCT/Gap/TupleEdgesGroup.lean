module

public import QGCT.Gap.TupleEdgesRead

/-!
# Group indicators and coordinates with shared minterms

Each tag appears once per endpoint. The sum of group fiber
sizes is exactly 2^g, independently of the number of groups.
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


def tags (g d : ℕ) : Pool (arity g d) :=
  Set.range fun w : BitString g => fun x : BitString (arity g d) => decide (tag x = w)

def fibers (P : Scheme g G) (b : Bool) (i : Fin G) :=
  univ.filter fun w => group P w b = i

def modes (P : Scheme g G) (d : ℕ) (b : Bool) : Pool (arity g d) :=
  Set.range (hasGroup P d b)

def pieces (g d : ℕ) : Pool (arity g d) :=
  ⋃ p : Bool × Bool, Set.range (digit (d:=d) g p.1 p.2)

theorem tags_cost (g d : ℕ) :
    Synthesis interpretation (inputs _) (tags g d) (3*2^g) :=
  Library.linear g (fun i x => x (key g d i)) (fun _ => ⟨_,rfl⟩)

theorem pieces_cost (g d : ℕ) :
    Synthesis interpretation (inputs _) (pieces g d) (12*2^d) := by
  have hh (p : Bool × Bool) : Synthesis interpretation (inputs _)
      (Set.range (digit (d:=d) g p.1 p.2)) (3*2^d) :=
    Library.linear d (fun i x => x (index g d p.1 p.2 i)) (fun _ => ⟨_,rfl⟩)
  have hi := Synthesis.iUnion (fun p : Bool × Bool => Set.range (digit (d:=d) g p.1 p.2))
    (fun _ => 3*2^d) hh
  simpa only [pieces,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
    smul_eq_mul,← mul_assoc,show (2:ℕ)*2*3=12 by decide] using hi

theorem total (P : Scheme g G) (b : Bool) :
    ∑ i, (fibers P b i).card = 2^g := by
  simpa [fibers,rows] using sum_card_fiberwise_eq_card_filter univ univ (fun w => group P w b)

theorem group_cost (P : Scheme g G) (b : Bool) (i : Fin G) {U : Pool (arity g d)}
    (hu : tags g d ⊆ U) :
    Synthesis interpretation U {hasGroup P d b i} ((fibers P b i).card+1) := by
  let f := fun w : BitString g => fun x : BitString (arity g d) => decide (tag x = w)
  have hh := Synthesis.exists_mem (fibers P b i) f (fun _ => 0)
    (fun w _ => Synthesis.of_mem (hu ⟨w,rfl⟩))
  have he : (fun x => decide (∃ w ∈ fibers P b i, f w x = true)) = hasGroup P d b i := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [f,fibers,hasGroup]
  rw [he] at hh
  simpa using hh

theorem modes_cost (P : Scheme g G) (b : Bool) {U : Pool (arity g d)}
    (hu : tags g d ⊆ U) :
    Synthesis interpretation U (modes P d b) (2^g+G) := by
  simpa [modes,sum_add_distrib,total] using Synthesis.family (hasGroup P d b)
    (fun i => (fibers P b i).card+1) (fun i => group_cost P b i hu)

end Edges

end Cells

end QGCT.Gap.Tuple