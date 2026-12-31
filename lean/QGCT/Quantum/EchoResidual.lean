module

public import QGCT.Quantum.EchoSparse

/-!
# The least sensitivity of a residual description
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

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}

variable {Advice Symbol : Type} {θ : (J → Bool) → Advice} {d : ℕ}
    {T : Test f J}

/-- Total changes over the directed edges of the cube. -/
def weight (z : (J → Bool) → Symbol) :=
  influence (fun x (_ : Unit) => z x) ()

/-- The residual alphabet is unrestricted. The set of fibers is
a common alphabet covering every possible choice of symbols. -/
def Easy (θ : (J → Bool) → Advice) (z : (J → Bool) → Bool) (d : ℕ) :=
  ∃ F : (J → Bool) → Set (J → Bool), weight F ≤ d*Fintype.card (J → Bool) ∧
    ∀ x y, θ x = θ y → F x = F y → z x = z y

def part (F : (J → Bool) → Symbol) (x : J → Bool) := {y | F y = F x}

omit [Fintype J] in
@[simp] lemma part_iff (F : (J → Bool) → Symbol) (x y) :
    part F x = part F y ↔ F x = F y := by
  constructor
  · intro h
    exact show x ∈ part F y from h ▸ (show x ∈ part F x from rfl)
  intro h
  simp [part,h]

@[simp] lemma part_weight (F : (J → Bool) → Symbol) : weight (part F) = weight F := by
  unfold weight influence
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [paid]

theorem easy {z : (J → Bool) → Bool} (F : (J → Bool) → Symbol)
    (hw : weight F ≤ d*Fintype.card (J → Bool))
    (hd : ∀ x y, θ x = θ y → F x = F y → z x = z y) : Easy θ z d :=
  ⟨part F,(part_weight F).trans_le hw,fun _ _ e h => hd _ _ e ((part_iff _ _ _).mp h)⟩

namespace Test

variable (T : Test f J) (C : Circuit signature n 1)

def signal (g : Fin C.size) (x : J → Bool) :=
  C.program.trace interpretation (T.row x) (.gate g)

/-- Distinct gates that remain expensive under every local recoding
relative to this one shared dictionary. -/
def hard (θ : (J → Bool) → Advice) (d : ℕ) :=
  univ.filter fun g : Fin C.size => ¬ Easy θ (T.signal C g) d

lemma hard_iff {g : Fin C.size} :
    g ∈ T.hard C θ d ↔ ¬ Easy θ (T.signal C g) d := by simp [hard]

theorem expensive {g : Fin C.size} (hg : g ∈ T.hard C θ d) (F : (J → Bool) → Symbol)
    (hd : ∀ x y, θ x = θ y → F x = F y → T.signal C g x = T.signal C g y) :
    d*Fintype.card (J → Bool) < weight F :=
  lt_of_not_ge fun h => (T.hard_iff C).mp hg (easy F h hd)

theorem changes {g : Fin C.size} (hg : g ∈ T.hard C θ d) :
    d*Fintype.card (J → Bool) < weight (T.signal C g) :=
  T.expensive C hg _ fun _ _ _ e => e

end Test

end QGCT.Quantum.Echo
