module

public import QGCT.Refinement.Increment

/-!
# The minimum rank distance and its exact code formula
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open Matrix Cslib
open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

open QGCT.Transport
variable {n j k d : ℕ}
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

def distances (F G : BitString n → BitString j) : Set ℕ :=
  {r | ∃ U : GL V ℂ, UniformTransport h F G U ∧ (U.val-1).rank = r}

def loss (F G : BitString n → BitString j) := sInf (distances h F G)

theorem minimum (hc : Counts F G) : IsLeast (distances h F G) (loss h F G) := by
  obtain ⟨U,hu⟩ := (recognition h F G).mpr hc
  have hn : (distances h F G).Nonempty := ⟨_,U,hu,rfl⟩
  exact ⟨Nat.sInf_mem hn,fun _ hs => Nat.sInf_le hs⟩

theorem loss_code (hc : Counts F G) : ∃ W : Submodule ℂ (V → ℂ),
    LocalCode F G W ∧ Fintype.card V ≤ loss h F G + finrank ℂ W := by
  obtain ⟨U,hu,he⟩ := (minimum h hc).1
  obtain ⟨_,W,hd,hw⟩ := (code_iff h _).mp ⟨U,hu,he.le⟩
  exact ⟨W,hw,hd⟩

theorem code_bound (hc : Counts F G) {W : Submodule ℂ (V → ℂ)} (hw : LocalCode F G W) :
    loss h F G + finrank ℂ W ≤ Fintype.card V := by
  have hf := Submodule.finrank_le W
  rw [finrank_pi] at hf
  obtain ⟨U,hu,he⟩ := (code_iff h (Fintype.card V - finrank ℂ W)).mpr
    ⟨hc,W,by omega,hw⟩
  have hl := (minimum h hc).2 (show (U.val-1).rank ∈ distances h F G from ⟨U,hu,rfl⟩)
  omega

theorem code_maximum (hc : Counts F G) : ∃ W : Submodule ℂ (V → ℂ),
    LocalCode F G W ∧ loss h F G + finrank ℂ W = Fintype.card V := by
  obtain ⟨W,hw,hv⟩ := loss_code h hc
  exact ⟨W,hw,le_antisymm (code_bound h hc hw) hv⟩

omit [Fintype Q] [DecidableEq Q] in
theorem compose_counts (hc : Counts F G) (π : BitString j → BitString k) :
    Counts (π ∘ F) (π ∘ G) := by
  obtain ⟨e,he⟩ := counts_iff.mp hc
  exact counts_iff.mpr ⟨e,fun i => congrArg π (he i)⟩

omit [Fintype Q] [DecidableEq Q] in
theorem invariant_iff {W : Submodule ℂ (V → ℂ)} :
    Invariant W ↔ ∀ γ : Γ, Preserved W (MulAction.toPerm γ) :=
  Iff.rfl
end QGCT.Refinement
