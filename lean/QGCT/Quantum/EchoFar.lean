module

public import QGCT.Quantum.EchoShift

/-!
# A common family of long separated pairs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token

variable {m r t h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical

def rows (m : ℕ) := (m+4)/10
def columns (m : ℕ) := m-1-5*rows m

abbrev Labels (m : ℕ) := Fin (rows m) × Fin (columns m)

/-- The token construction with a fixed labeling and cyclic order. -/
structure Grid (m : ℕ) where
  labeling : Node (Fin (rows m)) (Fin (columns m)) ≃ Fin m
  σ : Perm (Fin (columns m))
  cyclic : σ.IsCycleOn Set.univ

def Grid.test (G : Grid m) := paired G.labeling G.σ G.cyclic

lemma sizes (hm : 32 ≤ m) :
    5*rows m + columns m + 1 = m ∧ 2 ≤ columns m ∧ m*m ≤ 22*(rows m*columns m) := by
  let a := (m+4)/10
  let b := m-1-5*a
  change 5*a+b+1 = m ∧ 2 ≤ b ∧ m*m ≤ 22*(a*b)
  have h₁ : 10*a ≤ m+4 := by unfold a; omega
  have h₂ : m ≤ 10*a+5 := by unfold a; omega
  have he : 5*a+b+1 = m := by unfold b; omega
  refine ⟨he,by omega,?_⟩
  have h₃ := Nat.mul_le_mul_left (m+4-10*a) h₂
  have h₄ := Nat.sub_add_cancel h₁
  have h₅ : m*m ≤ 20*(a*b) + 2*m + 24 := by
    linarith only [h₁,h₃,congrArg (fun x => x*m) h₄,congrArg (fun x => x*(10*a+5)) h₄,
      congrArg (fun x => 20*a*x) he]
  linarith only [h₅,hm,Nat.mul_le_mul_right m hm]

/-- All radii up to r operate simultaneously in this one family. -/
structure Distant (C : Circuit signature (m*m) 1) (r : ℕ) extends Grid m where
  selected : Finset (Labels m)
  count : m*m ≤ 44*selected.card
  far : toGrid.test.Far C selected r

theorem distant (C : Circuit signature (m*m) 1) (hm : 32 ≤ m) (hr : 20*6^r ≤ m) :
    Nonempty (Distant C r) := by
  obtain ⟨h₁,h₂,h₃⟩ := sizes hm
  let g : Node (Fin (rows m)) (Fin (columns m)) ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Token.card,Fintype.card_fin,Fintype.card_fin,h₁])
  obtain ⟨σ,hσ,_⟩ := (univ : Finset (Fin (columns m))).exists_cycleOn
  rw [coe_univ] at hσ
  let _ : NeZero (rows m) := ⟨by unfold rows;omega⟩
  obtain ⟨s,S,hS,he⟩ := many_far g σ C r (by unfold rows;omega)
  exact ⟨⟨⟨shift g s,σ,hσ⟩,S,by omega,he⟩⟩

def volume (J : Type) [Fintype J] := Fintype.card (J → Bool)

namespace Distant

variable (D : Distant C r)

private lemma arithmetic (m n U t h B P : ℕ) (hc : m*m ≤ 44*n)
    (he : t*(n*U) ≤ P*(t*(h*U)) + B) :
    t*(m*m)*U ≤ 44*(P*(t*(h*U)) + B) := by
  linarith only [Nat.mul_le_mul_left (t*U) hc,he]

theorem load {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (Labels m → Bool) → Advice} {z : (Labels m → Bool) → Site C → Symbol}
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (ht : t ≤ r)
    (hd : Describes (D.test.records C) θ z) (he : Fintype.card Advice ≤ 2^h) :
    t*(m*m)*volume (Labels m) ≤
      44*(Venue.palette 6 t*(t*(h*volume (Labels m))) + ∑ v, influence z v) := by
  have hs : D.test.Far C D.selected t := fun _ hi e => D.far _ hi ((venue C).mono _ ht e)
  exact arithmetic _ _ _ _ _ _ _ D.count (D.test.load C hc hs hd he)

end Distant

end QGCT.Quantum.Echo
