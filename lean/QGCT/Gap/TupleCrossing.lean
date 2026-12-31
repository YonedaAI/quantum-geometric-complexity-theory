module

public import QGCT.Gap.TupleEdgesLimit

/-!
# Two distinct representations of part of the decoder

The group tag selects either a shared label or one of two
ordered cross labels. Shared labels use both banks, but in
the second bank the two column coordinates are exchanged.
Cross labels use one endpoint in each bank. A reserved value
handles equality of the two column coordinates.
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


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}


abbrev Mode := Option Bool

def active (m : Mode) (s b : Bool) := m = none ∨ m = some (s ^^ b)

def clean {α : Type} (x y : α) : Option α := if x = y then none else some y

theorem clean_ne {α : Type} (x y : α) : clean x y ≠ some x := by
  unfold clean
  split
  · simp
  next h => simp [Ne.symm h]

theorem clean_injective {α : Type} (x : α) : Function.Injective (clean x) := by
  intro y z he
  unfold clean at he
  split_ifs at he <;> grind

def color {α : Type} (m : Mode) (v : Bool → α) (s b : Bool) : Option α :=
  if s then if m = none then some (v (!b)) else clean (v (!b)) (v b) else some (v b)

theorem shared_unique {α : Type} {m : Mode} {x y : Bool → α} {s : Bool}
    (ha : ∀ b, active m s b)
    (hc : ∀ b, color m x s b = color none y s b) : m = none ∧ x = y := by
  have he : m = none := by
    have h₁ := ha false
    have h₂ := ha true
    cases s <;> simp [active] at h₁ h₂ <;> grind
  subst m
  refine ⟨rfl,?_⟩
  funext b
  cases s with
  | false => simpa [color] using hc b
  | true => simpa [color] using hc (!b)

theorem cross_unique {α : Type} {m : Mode} {x y : Bool → α} (b : Bool)
    (ha : active m false b)
    (h₁ : color m x false b = color (some b) y false b)
    (h₂ : color m x true (!b) = color (some b) y true (!b)) :
    m = some b ∧ x = y := by
  have he : x b = y b := by simpa [color] using h₁
  rcases ha with hm|hm
  · rw [hm] at h₂
    simp [color,he] at h₂
    exact (clean_ne _ _ h₂.symm).elim
  have ht : m = some b := by simpa using hm
  rw [ht] at h₂
  simp [color,he] at h₂
  have hu := clean_injective _ h₂
  refine ⟨ht,?_⟩
  funext a
  cases a <;> cases b <;> first | exact he | exact hu

end Crossing

end Cells

end QGCT.Gap.Tuple