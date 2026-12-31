module

public import QGCT.Transport.Profile
public import QGCT.Masking.QueryVectorLabelSupport

/-!
# Rank profiles for all marked Frobenius operators and all common sections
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

/-- Flatten all three quantifiers into a single family of matrices.
No generators or sections are dropped. -/
def operators (F : BitString n → BitString j) : Index → Matrix V V ℂ :=
  fun t => (t.1.induce (probeParameter h (t.2.1 ∘ F)) t.2.2).val

theorem operators_iff (U : GL V ℂ) :
    UniformTransport h F G U ↔ Intertwines (operators h F) (operators h G) U.val := by
  constructor
  · intro hu t
    exact congrArg Units.val (hu t.1 t.2.1 t.2.2)
  · intro hu s π γ
    exact Units.ext (hu (s,π,γ))

/-- Matching the one-address distribution supplies the initial
isomorphism. The tested rank is relative to any reference matrix. -/
theorem arithmetic (hf : Synchronous d F G) (hd : 1 ≤ d) (P : Matrix V V ℂ) (r : ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ (U.val-P).rank ≤ r) ↔
    ∃ A B, Intertwines (operators h F) (operators h G) A ∧
      Intertwines (operators h G) (operators h F) B ∧ (errors P A B).rank ≤ r := by
  obtain ⟨R,_,hr⟩ := Synchronous.uniform h hf hd
  simp only [operators_iff]
  exact rank_iff ((operators_iff h R).mp hr) P r

theorem arithmetic_profile {J Λ : Type*} [Fintype J]
    (hf : Synchronous d F G) (hd : 1 ≤ d)
    (S P : Λ → Matrix V J ℂ) (r : Λ → ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ ∀ i, (U.val * S i - P i).rank ≤ r i) ↔
    (∃ A B, Intertwines (operators h F) (operators h G) A ∧
      Intertwines (operators h G) (operators h F) B ∧
      ∀ i, (fromRows (A*S i-P i) (B*P i-S i)).rank ≤ r i) := by
  obtain ⟨R,_,hr⟩ := Synchronous.uniform h hf hd
  simp only [operators_iff]
  exact profile ((operators_iff h R).mp hr) S P r

theorem arithmetic_prescribe {J : Type*}
    (hf : Synchronous d F G) (hd : 1 ≤ d) (S P : Matrix V J ℂ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ U.val * S = P) ↔
    (∃ A, Intertwines (operators h F) (operators h G) A ∧ A*S = P) ∧
    (∃ B, Intertwines (operators h G) (operators h F) B ∧ B*P = S) := by
  obtain ⟨R,_,hr⟩ := Synchronous.uniform h hf hd
  simp only [operators_iff]
  exact prescribe ((operators_iff h R).mp hr) S P
end QGCT.Transport
