module

public import QGCT.Transport.Local

/-!
# A single pass over rotated columns tests every prescription
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix Cslib
open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

variable {n j d : ℕ}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H
local notation "V" => (Q → BitString n)
local notation "Index" => CosetSection H × BooleanFunction j × Gal(Extension K p l / K)
variable {F G : BitString n → BitString j}
set_option synthInstance.maxSize 1024

local notation "Γ" => Gal(Extension K p l / K)
variable {J : Type*}

def rotations (S P : Matrix V J ℂ) :=
  cycleSpan (fun γ : Γ => turn γ) S P

omit [Fintype Q] [DecidableEq Q] in
theorem rotated_contains (S P : Matrix V J ℂ) (i : J) :
    paircol S P i ∈ rotations S P := by
  apply paircol_mem
  intro x
  funext q
  simp [turn]

omit [Fintype Q] [DecidableEq Q] in
theorem rotated_stable (S P : Matrix V J ℂ) : Stable (rotations S P) := by
  apply cycle_stable
  intro a b x
  funext q
  simp [turn,mul_smul]

/-- Observe only the unsigned rotations of the original columns. On
each tuple label, their linear dependencies have to agree exactly. -/
theorem local_test (S P : Matrix V J ℂ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ U.val * S = P) ↔
    Counts F G ∧ Compatible (labels F) (labels G) (rotations S P) := by
  constructor
  · rintro ⟨U,hu,he⟩
    exact ⟨necessary h hu, graph_test h hu (graph_contains _ (commutes_turn h hu) he)⟩
  · rintro ⟨hc,hr⟩
    exact local_extension h hc (rotated_stable S P) hr S P (rotated_contains S P)

theorem local_profile {Λ : Type*} [Fintype J]
    (S P : Λ → Matrix V J ℂ) (r : Λ → ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ ∀ i, (U.val * S i - P i).rank ≤ r i) ↔
    Counts F G ∧ ∃ W : Λ → Submodule ℂ (J → ℂ),
      (∀ i, Fintype.card J ≤ r i + finrank ℂ (W i)) ∧
      Compatible (labels F) (labels G) (rotations (bundle S W) (bundle P W)) := by
  constructor
  · rintro ⟨U,hu,he⟩
    obtain ⟨W,hw,hd⟩ := (family_witness _ _ _ _).mp he
    have k := (local_test h _ _).mp ⟨U,hu,hd⟩
    exact ⟨k.1,W,hw,k.2⟩
  · rintro ⟨hc,W,hw,ht⟩
    obtain ⟨U,hu,he⟩ := (local_test h _ _).mpr ⟨hc,ht⟩
    exact ⟨U,hu,(family_witness _ _ _ _).mpr ⟨W,hw,he⟩⟩
end QGCT.Transport
