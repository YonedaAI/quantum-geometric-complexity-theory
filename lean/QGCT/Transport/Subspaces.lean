module

public import QGCT.Transport.Agreement
public import QGCT.Transport.Adjoint

/-!
# Exact rank profiles via observable subspaces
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

/-- Joint extension is essential: all restricted columns must be
consistent with the same observable relation. -/
theorem large_spaces {J Λ : Type*} [Fintype J]
    (S P : Λ → Matrix V J ℂ) (r : Λ → ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ ∀ i, (U.val * S i - P i).rank ≤ r i) ↔
    Counts F G ∧ ∃ W : Λ → Submodule ℂ (J → ℂ),
      (∀ i, Fintype.card J ≤ r i + finrank ℂ (W i)) ∧
      Clean (observed (operators h F) (operators h G) (bundle S W) (bundle P W)
        (Fintype.card V)) := by
  constructor
  · rintro ⟨U,hu,he⟩
    obtain ⟨W,hw,hd⟩ := (family_witness _ _ _ _).mp he
    have k := (observation_criterion h _ _).mp ⟨U,hu,hd⟩
    exact ⟨k.1,W,hw,k.2⟩
  · rintro ⟨hc,W,hw,ht⟩
    obtain ⟨U,hu,he⟩ := (observation_criterion h _ _).mpr ⟨hc,ht⟩
    exact ⟨U,hu,(family_witness _ _ _ _).mpr ⟨W,hw,he⟩⟩

/-- The rank distance from any reference P is at most r iff some subspace
of codimension at most r gives a consistent pair of observations. -/
theorem large_space (P : Matrix V V ℂ) (r : ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ (U.val-P).rank ≤ r) ↔
    Counts F G ∧ ∃ W : Submodule ℂ (V → ℂ),
      Fintype.card V ≤ r + finrank ℂ W ∧
      Clean (observed (operators h F) (operators h G) (frame W) (P * frame W)
        (Fintype.card V)) := by
  constructor
  · rintro ⟨U,hu,he⟩
    obtain ⟨W,hw,hd⟩ := (rank_witness _ _ _).mp he
    have k := (observation_criterion h _ _).mp ⟨U,hu,hd⟩
    exact ⟨k.1,W,hw,k.2⟩
  · rintro ⟨hc,W,hw,ht⟩
    obtain ⟨U,hu,he⟩ := (observation_criterion h _ _).mpr ⟨hc,ht⟩
    exact ⟨U,hu,(rank_witness _ _ _).mpr ⟨W,hw,he⟩⟩
end QGCT.Transport
