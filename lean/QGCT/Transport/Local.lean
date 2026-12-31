module

public import QGCT.Transport.Rotation
public import QGCT.Transport.CycleSpan

/-!
# Stability of independent label restrictions under every arithmetic probe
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

def Stable (R : Submodule ℂ (Pairs V)) :=
  ∀ (γ : Γ) (z : Pairs V), z ∈ R → pullback (turn γ) z ∈ R

theorem stable_pieces {R : Submodule ℂ (Pairs V)} (hs : Stable R) :
    Closed (action (operators h F)) (action (operators h G)) (pieces (labels F) (labels G) R) := by
  rintro ⟨s,π,γ⟩ v hv b
  obtain ⟨z,hz,hf,hg⟩ := hv (turn γ b)
  refine ⟨_,R.smul_mem (weight h s π γ b) (hs γ z hz),?_,?_⟩
  · intro y hy
    change (operators h F (s,π,γ) *ᵥ v.1.ofLp) y =
      weight h s π γ b * z.1 (turn γ y)
    rw [rotated_action,hy]
    exact congrArg (_ * ·) (hf (turn γ y) (congrArg (turn γ) hy))
  · intro y hy
    change (operators h G (s,π,γ) *ᵥ v.2.ofLp) y =
      weight h s π γ b * z.2 (turn γ y)
    rw [rotated_action,hy]
    exact congrArg (_ * ·) (hg (turn γ y) (congrArg (turn γ) hy))

theorem local_extension {R : Submodule ℂ (Pairs V)} (hc : Counts F G) (hs : Stable R)
    (hr : Compatible (labels F) (labels G) R)
    {J : Type*} (S P : Matrix V J ℂ) (hSP : ∀ j, paircol S P j ∈ R) :
    ∃ U : GL V ℂ, UniformTransport h F G U ∧ U.val * S = P := by
  apply (observation_criterion h S P).mpr
  refine ⟨hc,clean_le hr.clean ?_⟩
  exact reach_le (stable_pieces h hs) (fun j => pieces_mem _ (hSP j)) _

theorem commutes_turn {U : GL V ℂ} (hu : UniformTransport h F G U)
    (γ : Γ) (v : V → ℂ) : U.val *ᵥ (v ∘ turn γ) = (U.val *ᵥ v) ∘ turn γ := by
  obtain ⟨s,_⟩ := exists_unitWeight h
  let T := (s.induce (probeParameter h (fun _ => false : BooleanFunction n)) γ).val
  have he : U.val*T=T*U.val := congrArg Units.val (hu s (fun _ => false) γ)
  rw [← rotated_plain h s, ← rotated_plain h s, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congrArg (· *ᵥ v) he

theorem graph_test {R : Submodule ℂ (Pairs V)} {U : GL V ℂ} (hu : UniformTransport h F G U)
    (hg : ∀ z ∈ R, U.val *ᵥ z.1 = z.2) : Compatible (labels F) (labels G) R := by
  have hi := (operators_iff h U⁻¹).mpr ((operators_iff h U).mp hu).inv
  exact graph_compatible (label_support h hu) (label_support h hi) hg
end QGCT.Transport
