module

public import QGCT.Cycles.SatCloudRank

/-!
# The three pieces of a raw word at a cut

A left boundary can contain an unfinished clause and an unfinished
literal. Beyond complete syntax, only a single pending address and
finitely many tag and sign states are needed at the boundary.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Summary
variable {w u v z : Word} {A B : CNF ℕ} {C D : Clause ℕ} {τ : ℕ → Bool}

open Census (edge edge_shape raw tag_length remainder)
open QGCT.Deletion (tag_suffix)

structure Content where
  closed : CNF ℕ
  pending : Clause ℕ
  digits : Word

def mass (C : Clause ℕ) := (C.map fun l => l.1.size).sum

def load (A : CNF ℕ) := (A.map mass).sum

def Content.cost (X : Content) := load X.closed + mass X.pending + X.digits.length

theorem load_eq (A : CNF ℕ) : load A = (A.vars.map Nat.size).sum := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    rw [load,List.map_cons,List.sum_cons,← load,ih]
    simp [CNF.vars,mass,Function.comp_def]

structure Head (x : Word) where
  done : Word
  rest : Word
  tail : Word
  aligned : Aligned done
  ending : tail = [] ∨ tail = [true]
  shape : x = done ++ (QGCT.First.tag rest ++ tail)

def head (x : Word) : Head x := by
  have he : Nonempty (Head x) := by
    obtain ⟨u,v,w,h₁,h₂,h₃⟩ := remainder x
    exact ⟨⟨u,v,w,h₁,h₂,h₃⟩⟩
  exact Classical.choice he

theorem Head.length (H : Head x) : H.done.length + 2*H.rest.length ≤ x.length := by
  have he := congrArg List.length H.shape
  rw [List.length_append,List.length_append,Census.tag_length] at he
  omega

def left (x : Word) : Content :=
  let H := head x
  let F := head H.rest
  ⟨formula H.done,clause F.done,undelimit F.rest⟩

theorem left_cost (x : Word) : 8*(left x).cost ≤ x.length := by
  let H := head x
  let F := head H.rest
  have h₀ := H.length
  have h₁ := F.length
  have ha := names H.done
  have hb := clause_names F.done
  have hc := length_undelimit_add_dropDelimited_le F.rest
  unfold left Content.cost mass
  rw [load_eq]
  dsimp only [H,F] at *
  omega

abbrev Mode := Bool × Bool × Option Bool × Option Bool × Option Bool × Option Bool

def mode (x : Word) : Mode :=
  let H := head x
  let F := head H.rest
  (decide (H.rest ≠ []),decide (F.rest ≠ []),H.tail.head?,F.tail.head?,
    (Census.edge F.rest).head?,(dropDelimited F.rest).head?)

def outer (m : Mode) (y : Word) := m.2.2.1.toList ++ y
def inner (m : Mode) (y : Word) := m.2.2.2.1.toList ++ undelimit (outer m y)
def ending (m : Mode) (y : Word) :=
  m.2.2.2.2.1.toList ++ (m.2.2.2.2.2.toList ++ undelimit (inner m y))

def right (m : Mode) (y : Word) : Content :=
  ⟨formula (dropDelimited (outer m y)),clause (dropDelimited (inner m y)),
    undelimit (ending m y)⟩

theorem option_length (u : Option Bool) : u.toList.length ≤ 1 := by cases u <;> simp

theorem right_cost (m : Mode) (y : Word) : 8*(right m y).cost ≤ y.length+11 := by
  let U := outer m y
  let V := inner m y
  let W := ending m y
  have hu : U.length ≤ y.length+1 := by
    rw [show U = m.2.2.1.toList ++ y from rfl,List.length_append]
    have := option_length m.2.2.1
    omega
  have hv : V.length ≤ (undelimit U).length+1 := by
    change (m.2.2.2.1.toList ++ undelimit U).length ≤ _
    rw [List.length_append]
    have := option_length m.2.2.2.1
    omega
  have hw : W.length ≤ (undelimit V).length+2 := by
    change (m.2.2.2.2.1.toList ++ (m.2.2.2.2.2.toList ++ undelimit V)).length ≤ _
    rw [List.length_append,List.length_append]
    have := option_length m.2.2.2.2.1
    have := option_length m.2.2.2.2.2
    omega
  have h₀ := length_undelimit_add_dropDelimited_le U
  have h₁ := length_undelimit_add_dropDelimited_le V
  have h₂ := length_undelimit_add_dropDelimited_le W
  have ha := names (dropDelimited U)
  have hb := clause_names (dropDelimited V)
  change 8*(load (formula (dropDelimited U)) + mass (clause (dropDelimited V)) +
    (undelimit W).length) ≤ _
  rw [load_eq,mass]
  omega


end Summary

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
