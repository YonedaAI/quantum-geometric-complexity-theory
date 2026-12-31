module

public import QGCT.Quantum.SatWeaveCounting

/-!
# A unary context with capped semantic cost
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

/-- A pending unary context. With no incoming control the two sides
are identical. The cost bound is uniform in the control bit. -/
structure Context (μ : Gauge Ω) (s : ℕ) (f : Signal Ω) where
  control : Signal Ω
  side : Bool → Signal Ω
  links : ℕ
  weight : ℕ
  bound : weight ≤ s
  narrow : links ≤ 1
  small : ∀ i, μ.price (side i) ≤ weight
  correct : ∀ x, side (control x) x = f x
  plain : links = 0 → ∀ i, side i = f
  costly : links ≠ 0 → s < 2*μ.price f

namespace Context

def free (h : μ.price f ≤ s) : Context μ s f where
  control _ := false
  side _ := f
  links := 0
  weight := μ.price f
  bound := h
  narrow := by decide
  small _ := le_rfl
  correct _ := rfl
  plain _ _ := rfl
  costly he := (he rfl).elim

def raised (h : s < 2*μ.price f) : Context μ s f where
  control := f
  side i _ := i
  links := 1
  weight := 0
  bound := Nat.zero_le _
  narrow := le_rfl
  small _ := (μ.constant _).le
  correct _ := rfl
  plain he := (Nat.one_ne_zero he).elim
  costly _ := h

def value (D : Context μ s f) := 5*D.weight + 4*s*D.links

lemma free_value (h : μ.price f ≤ s) : (free h).value = 5*μ.price f := by
  simp [value,free]

lemma raised_value (h : s < 2*μ.price f) : (raised h).value = 4*s := by
  simp [value,raised]

/-- This invariant includes the semantic cap. It is never expensive to
keep a control-free signal merely because its syntactic formula is large. -/
def Accurate (D : Context μ s f) := D.links = 0 → D.weight = μ.price f

lemma free_accurate (h : μ.price f ≤ s) : (free h).Accurate := fun _ => rfl

lemma raised_accurate (h : s < 2*μ.price f) : (raised h).Accurate :=
  fun he => (Nat.one_ne_zero he).elim

lemma clipped (D : Context μ s f) (hd : D.Accurate) :
    D.value ≤ 18 * min s (μ.price f) := by
  have hw := D.bound
  unfold value
  by_cases h : D.links = 0
  · rw [hd h,h,Nat.mul_zero]
    have := hd h
    omega
  have hi := D.costly h
  have he : D.links = 1 := by have := D.narrow;omega
  rw [he,Nat.mul_one]
  omega

lemma from_control (D : Context μ s f) {x y : Ω} (h : D.control x = D.control y)
    (hs : ∀ i, D.side i x = D.side i y) : f x = f y := by
  exact (D.correct x).symm.trans ((hs _).trans (by rw [h,D.correct]))

end Context

end QGCT.Quantum.SatWeave
