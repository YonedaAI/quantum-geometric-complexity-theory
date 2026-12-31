module

public import QGCT.Sight.Panels

/-!
# The public decision and the exact acceptance predicate on every witness
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Sight

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Catalog.Split
variable {n : ℕ}

def takeAssignment (w : List Bool) (i : Fin n) := w.getD i.val false

theorem check (z : BitString (n+1)) (b : Bool) (w : List Bool) :
    sat.check (word z b,w) = true ↔ b = z 0 ∧ takeAssignment w = z := by
  rw [sat_check,word,cnfDecoder.decode_enc,SAT.verifier,panel_ok]
  simp only [assignment,takeAssignment,funext_iff]

theorem decision (z : BitString (n+1)) (b : Bool) :
    word z b ∈ sat.language ↔ b = z 0 := by
  rw [sat_language]
  change cnfDecoder.decode (encCNF (panel z b)) ∈ SAT ↔ _
  rw [cnfDecoder.decode_enc]
  constructor
  · rintro ⟨τ,h⟩
    exact ((panel_ok z b τ).mp h).1
  intro he
  let τ := fun i : ℕ => if h : i < n+1 then z ⟨i,h⟩ else false
  exact ⟨τ,(panel_ok z b τ).mpr ⟨he,fun i => by simp only [τ,dite_eq_left i.isLt]⟩⟩

theorem publicTest :
    ∃ L ∈ P encBits, (∀ x ∈ L, x ∈ sat.language) ∧
      ∀ m : ℕ, ∀ z : BitString (m+1), ∀ b,
      (word z b ∈ L ↔ word z b ∈ sat.language) := by
  exact ⟨twin,twin_poly,fun _ hx => twin_sound hx,fun _ z b => agrees (singleton z b)⟩
end QGCT.Sight
