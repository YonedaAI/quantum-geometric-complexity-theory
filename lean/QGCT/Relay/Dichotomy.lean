module

public import QGCT.Relay.Observer

/-!
# A zero-query versus superpolynomial-query dichotomy on the fixed binary language
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

open Sight

def emptyRun (n : ℕ) (b : Bool) : Process (BitString n) Unit where
  initial := EuclideanSpace.single (((fun _ => false),()),false) 1
  unit := by simp [EuclideanSpace.single]
  evolve := fun _ => LinearIsometryEquiv.refl ℂ _
  steps := 0
  measure := if b then 0 else 1
  effect := by
    intro v
    cases b with
    | false => simpa only [Bool.false_eq_true,↓reduceIte,prob_one] using
        And.intro (sq_nonneg ‖v‖) (le_refl (‖v‖^2))
    | true => simp [prob]

theorem zero_query {f : Word → Bool} (hf : ∀ x, x ∈ sat.language ↔ f x = true)
    (n : ℕ) (b : Bool) : Accurate f b (emptyRun n b) := by
  intro x _ he
  have hx := (hf x).trans (by rw [he] : f x = true ↔ b = true)
  cases b with
  | false =>
    refine ⟨fun h => False.elim (Bool.false_ne_true (hx.mp h)),fun _ => ?_⟩
    have hz := (emptyRun n false).unit
    change (2:ℝ)/3 ≤ prob 1 (emptyRun n false).initial
    rw [prob_one,hz]
    norm_num
  | true =>
    refine ⟨fun _ => ?_,fun hn => False.elim (hn (hx.mpr rfl))⟩
    change prob 0 (emptyRun n true).initial ≤ (1:ℝ)/3
    simp [prob]

/-- A single polynomial-time classical bit, arbitrary finite workspace and
arbitrary length- and bit-dependent quantum operations, with polynomial
query count. The number of queries drops to zero whenever this is possible. -/
theorem equality_iff :
    P encBits = NP encBits ↔
      ∃ f, ComputableInPolyTime f encBits encBool ∧ ∃ d, Assisted f d := by
  constructor
  · intro h
    have hp : sat.language ∈ P encBits := by rw [h]; exact sat.in_NP
    obtain ⟨f,hf,he⟩ := mem_P.mp hp
    exact ⟨f,hf,0,fun m b => ⟨Unit,inferInstance,emptyRun m b,Nat.zero_le _,zero_query he m b⟩⟩
  rintro ⟨f,hf,d,hd⟩
  by_contra h
  exact no_assistance h hf d hd

theorem separation_iff :
    P encBits ≠ NP encBits ↔
    ∀ f, ComputableInPolyTime f encBits encBool → ∀ a d N : ℕ,
      ∃ n ≥ N, ∃ r > a*(n+1)^d, Nonempty (Cloud f n r) := by
  refine ⟨fun h _ hf => clouds h hf,?_⟩
  intro h he
  obtain ⟨f,hf,d,hd⟩ := equality_iff.mp he
  obtain ⟨n,_,r,hr,⟨C⟩⟩ := h f hf 36 (d*2) 0
  exact hr.not_ge (C.bound hd)
end QGCT.Relay
