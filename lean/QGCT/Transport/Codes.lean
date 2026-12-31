module

public import QGCT.Transport.Channels
public import QGCT.Transport.OrbitTest

/-!
# A dimension formula for corrections relative to a rotation-equivariant reference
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

def Invariant (W : Submodule ℂ (V → ℂ)) :=
  ∀ (γ : Γ) (x : V → ℂ), x ∈ W → x ∘ turn γ ∈ W

def Equivariant (P : Matrix V V ℂ) :=
  ∀ (γ : Γ) (x : V → ℂ), P *ᵥ (x ∘ turn γ) = (P *ᵥ x) ∘ turn γ

theorem graph_invariant {P : Matrix V V ℂ} (hp : Equivariant P)
    {W : Submodule ℂ (V → ℂ)} (hw : Invariant W) :
    Stable (restrictedGraph W P) := by
  intro γ z hz
  obtain ⟨hx,he⟩ := mem_restricted.mp hz
  refine mem_restricted.mpr ⟨hw _ _ hx,?_⟩
  change P *ᵥ (z.1 ∘ turn γ) = z.2 ∘ turn γ
  rw [hp,he]

theorem ker_invariant {U P : Matrix V V ℂ} (hu : Equivariant U) (hp : Equivariant P) :
    Invariant (LinearMap.ker (U-P).mulVecLin) := by
  intro γ x hx
  apply agreement_ker.mpr
  rw [hp,hu,agreement_ker.mp hx]

theorem ker_agrees {U : GL V ℂ} (hu : UniformTransport h F G U)
    (P : Matrix V V ℂ) :
    Agrees (labels F) (labels G) P (LinearMap.ker (U.val-P).mulVecLin) := by
  apply (agrees_iff _ _ _ _).mpr
  apply graph_test h hu
  intro z hz
  obtain ⟨hx,he⟩ := mem_restricted.mp hz
  exact (agreement_ker.mp hx).trans he

theorem invariant_space {P : Matrix V V ℂ} (hp : Equivariant P) (r : ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ (U.val-P).rank ≤ r) ↔
    Counts F G ∧ ∃ W : Submodule ℂ (V → ℂ),
      Fintype.card V ≤ r + finrank ℂ W ∧ Invariant W ∧ Agrees (labels F) (labels G) P W := by
  constructor
  · rintro ⟨U,hu,he⟩
    refine ⟨necessary h hu,LinearMap.ker (U.val-P).mulVecLin,?_,
      ker_invariant (commutes_turn h hu) hp,ker_agrees h hu P⟩
    have hd := LinearMap.finrank_range_add_finrank_ker (U.val-P).mulVecLin
    rw [finrank_range_mulVecLin,finrank_pi] at hd
    exact hd ▸ Nat.add_le_add_right he _
  · rintro ⟨hc,W,hw,hs,ha⟩
    obtain ⟨U,hu,hf⟩ := local_extension h hc (graph_invariant hp hs)
      ((agrees_iff _ _ _ _).mp ha) _ _ (reference_mem P W)
    exact ⟨U,hu,(rank_witness _ _ _).mpr ⟨W,hw,hf⟩⟩

def LocalCode (F G : BitString n → BitString j) (W : Submodule ℂ (V → ℂ)) :=
  Invariant W ∧ ∀ x ∈ W, ∀ b, Vanish (labels F) b x ↔ Vanish (labels G) b x

theorem code_iff (r : ℕ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ (U.val-1).rank ≤ r) ↔
    Counts F G ∧ ∃ W : Submodule ℂ (V → ℂ),
      Fintype.card V ≤ r + finrank ℂ W ∧ LocalCode F G W := by
  have hp : Equivariant (1 : Matrix V V ℂ) := by
    intro γ x
    simp
  simpa only [LocalCode,Agrees,Matrix.one_mulVec] using
    (invariant_space h (F:=F) (G:=G) hp r)
end QGCT.Transport
