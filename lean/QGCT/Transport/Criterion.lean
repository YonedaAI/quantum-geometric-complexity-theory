module

public import QGCT.Transport.Arithmetic
public import QGCT.Transport.Histograms

/-!
# A multiplicity and determinantal criterion for simultaneous Frobenius transport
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

theorem necessary {U : GL V ℂ} (hu : UniformTransport h F G U) : Counts F G := by
  obtain ⟨e,he⟩ := perm_of_support (label_support h hu)
  exact descend e he

/-- Build a single permutation tensor power interchanging all marked
parameters. This intermediate isomorphism has no rank constraint. -/
theorem seed (hc : Counts F G) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h F G U := by
  obtain ⟨e,he⟩ := counts_iff.mp hc
  refine ⟨_,tensor_permutation_preservesCopy _ e,fun s π γ => ?_⟩
  have ht := induced_probe_transport h s e
    (f:=π ∘ F) (g:=π ∘ G) (fun x => congrArg π (he x)) γ
  dsimp only at ht
  rw [← ht,inv_mul_cancel_right]

theorem recognition (F G : BitString n → BitString j) :
    (∃ U : GL V ℂ, UniformTransport h F G U) ↔ Counts F G := by
  constructor
  · rintro ⟨_,hu⟩
    exact necessary h hu
  · intro hc
    obtain ⟨U,_,hu⟩ := seed h hc
    exact ⟨U,hu⟩

/-- The invertibility constraint disappears from the rank test.
The nonlinear constraints left after counting are simultaneous bounds
on ranks of affine matrices in the two systems of linear variables. -/
theorem criterion {J Λ : Type*} [Fintype J]
    (S P : Λ → Matrix V J ℂ) (r : Λ → ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ ∀ i, (U.val * S i - P i).rank ≤ r i) ↔
    Counts F G ∧ ∃ A B, Intertwines (operators h F) (operators h G) A ∧
      Intertwines (operators h G) (operators h F) B ∧
      ∀ i, (fromRows (A*S i-P i) (B*P i-S i)).rank ≤ r i := by
  constructor
  · rintro ⟨U,hu,hs⟩
    have e := (operators_iff h U).mp hu
    exact ⟨necessary h hu,(profile e S P r).mp ⟨U,e,hs⟩⟩
  · rintro ⟨hc,ht⟩
    obtain ⟨R,_,hr⟩ := seed h hc
    obtain ⟨U,hu,hs⟩ := (profile ((operators_iff h R).mp hr) S P r).mpr ht
    exact ⟨U,(operators_iff h U).mpr hu,hs⟩

theorem correction (P : Matrix V V ℂ) (r : ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ (U.val-P).rank ≤ r) ↔
    Counts F G ∧ ∃ A B, Intertwines (operators h F) (operators h G) A ∧
      Intertwines (operators h G) (operators h F) B ∧ (errors P A B).rank ≤ r := by
  constructor
  · rintro ⟨U,hu,hs⟩
    have e := (operators_iff h U).mp hu
    exact ⟨necessary h hu,(rank_iff e P r).mp ⟨U,e,hs⟩⟩
  · rintro ⟨hc,ht⟩
    obtain ⟨R,_,hr⟩ := seed h hc
    obtain ⟨U,hu,hs⟩ := (rank_iff ((operators_iff h R).mp hr) P r).mpr ht
    exact ⟨U,(operators_iff h U).mpr hu,hs⟩

theorem exact_columns {J : Type*} (S P : Matrix V J ℂ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ U.val * S = P) ↔
    Counts F G ∧
    (∃ A, Intertwines (operators h F) (operators h G) A ∧ A*S = P) ∧
    (∃ B, Intertwines (operators h G) (operators h F) B ∧ B*P = S) := by
  constructor
  · rintro ⟨U,hu,hs⟩
    have e := (operators_iff h U).mp hu
    exact ⟨necessary h hu,(prescribe e S P).mp ⟨U,e,hs⟩⟩
  · rintro ⟨hc,ht⟩
    obtain ⟨R,_,hr⟩ := seed h hc
    obtain ⟨U,hu,hs⟩ := (prescribe ((operators_iff h R).mp hr) S P).mpr ht
    exact ⟨U,(operators_iff h U).mpr hu,hs⟩
end QGCT.Transport
