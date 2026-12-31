module

public import QGCT.Transport.Criterion
public import QGCT.Transport.Observation
public import QGCT.Langlands.ArithmeticActive

/-!
# Adjoints of tensor induction and the finite Frobenius observation test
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

theorem induction_star {A L : Type*} [Group A] {D : Subgroup A}
    [Fintype (A ⧸ D)] [DecidableEq (A ⧸ D)] [Fintype L] [DecidableEq L]
    (s : CosetSection D) (ρ : D →* GL L ℂ)
    (hs : ∀ t : D, (ρ t⁻¹).val = (ρ t).valᴴ) (γ : A) :
    (s.induce ρ γ⁻¹).val = (s.induce ρ γ).valᴴ := by
  ext x y
  rw [CosetSection.induce_entry, conjTranspose_apply, CosetSection.induce_entry, star_prod]
  refine Fintype.prod_equiv (MulAction.toPermHom A (A ⧸ D) γ) _ _ (fun i => ?_)
  have he : s.transition γ⁻¹ i = (s.transition γ (γ • i))⁻¹ := by
    have t := s.transition_mul γ⁻¹ γ i
    rw [inv_mul_cancel, CosetSection.transition_one, inv_inv] at t
    exact eq_inv_of_mul_eq_one_left t.symm
  rw [he,hs,conjTranspose_apply,inv_inv]
  change _ = star ((ρ (s.transition γ (γ • i))).val (y (γ • i)) (x (γ⁻¹ • γ • i)))
  rw [inv_smul_smul]

omit [Fintype Q] [DecidableEq Q] in
theorem probe_star {L : Type*} [Fintype L] [DecidableEq L] (f : L → Bool) (a : H) :
    (probeParameter h f a⁻¹).val = (probeParameter h f a).valᴴ := by
  rw [map_inv, probeParameter_active]
  split
  · have he : (phaseUnit f)⁻¹ = phaseUnit f :=
      (eq_inv_of_mul_eq_one_left (show phaseUnit f * phaseUnit f = 1 by
         rw [← pow_two,phaseUnit_sq])).symm
    rw [he, phaseUnit_val]
    ext x y
    by_cases hy : x=y
    · subst y
      simp [Phase.matrix]
    · simp [Phase.matrix, hy, Ne.symm hy]
  · simp

theorem star_actions (F : BitString n → BitString j) :
    StarClosed (action (operators h F)) := by
  rintro ⟨s,π,γ⟩
  refine ⟨(s,π,γ⁻¹),?_⟩
  unfold action operators
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact congrArg toEuclideanLin (induction_star s _ (probe_star h (π ∘ F)) γ)

/-- No unknown matrix occurs on the right. The closure uses at most the
dimension of the induced space many rounds of matched observations. -/
theorem observation_criterion {J : Type*} (S P : Matrix V J ℂ) :
    (∃ U : GL V ℂ, UniformTransport h F G U ∧ U.val*S=P) ↔
      Counts F G ∧ Clean (observed (operators h F) (operators h G) S P (Fintype.card V)) := by
  constructor
  · rintro ⟨U,hu,hs⟩
    exact ⟨necessary h hu,observed_clean ((operators_iff h U).mp hu) hs _⟩
  · rintro ⟨hm,hc⟩
    obtain ⟨R,_,hr⟩ := seed h hm
    obtain ⟨U,hu,hs⟩ := (orbit_criterion ((operators_iff h R).mp hr)
      (star_actions h F) (star_actions h G) S P).mpr hc
    exact ⟨U,(operators_iff h U).mpr hu,hs⟩
end QGCT.Transport
