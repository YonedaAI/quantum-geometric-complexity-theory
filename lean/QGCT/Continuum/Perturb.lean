module

public import QGCT.Continuum.Arc
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Perturbing two coordinates while preserving the endpoints
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

def avoids (p q : Profile) := ZeroEnds p ∧ ZeroEnds q ∧
  ∀ t, p t = 0 → q t = 0 → envelope t = 0

theorem envelope_ends : ZeroEnds envelope := by
  simp [ZeroEnds,envelope,mix,left,right]

theorem away (S : Set ℝ) (hs : S.Finite) : (0:ℝ) ∈ closure Sᶜ := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a,ha,h⟩ := (Set.Ioo_infinite hε).exists_notMem_finite hs
  exact ⟨a,h,by rw [dist_comm,Real.dist_eq,sub_zero,abs_of_pos ha.1]; exact ha.2⟩

theorem nonzero_poly {S : Set Profile} (hs : IsClosed S)
    (h : ∀ P : Polynomial ℝ, P ≠ 0 → P.toContinuousMapOn Site ∈ S) (p : Profile) :
    p ∈ S := by
  have h0 : (0:Profile) ∈ S := by
    let cst : ℝ → Profile := ContinuousMap.const _
    have he : Continuous cst := by
      rw [show cst = fun r : ℝ => r • (1:Profile) by ext1 r; ext1 t; simp [cst]]
      fun_prop
    have hm : (0:ℝ) ∈ cst ⁻¹' S := by
      apply closure_minimal _ (hs.preimage he) (away {0} (Set.finite_singleton _))
      intro r hr
      have hn : r ≠ 0 := hr
      have hh := h (Polynomial.C r) (by simp [hn])
      have hu : (Polynomial.C r).toContinuousMapOn Site = cst r := by
        ext1 t
        exact Polynomial.eval_C
      rw [hu] at hh
      exact hh
    exact hm
  have hh : p ∈ closure {f | ∃ P : Polynomial ℝ, f = P.toContinuousMapOn Site} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨P,hP⟩ := exists_polynomial_near_continuousMap 0 1 p ε hε
    exact ⟨_,⟨P,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact hP⟩
  refine closure_minimal ?_ hs hh
  rintro f ⟨P,rfl⟩
  by_cases hP : P = 0
  · subst P
    rwa [show (0:Polynomial ℝ).toContinuousMapOn Site = 0 by ext1 t; exact Polynomial.eval_zero]
  exact h _ hP

theorem avoid_poly (P : Polynomial ℝ) (hp : P ≠ 0) {q : Profile} (hq : ZeroEnds q) :
    (envelope * P.toContinuousMapOn Site,q) ∈
      closure {v : Profile × Profile | avoids v.1 v.2} := by
  let X : Set Site := Subtype.val ⁻¹' {t | P.IsRoot t}
  have hx : X.Finite := (Polynomial.finite_setOfPred_isRoot hp).preimage Subtype.val_injective.injOn
  let S := (fun t : Site => -q t / envelope t) '' X
  let u : ℝ → Profile × Profile := fun a => (envelope * P.toContinuousMapOn Site,q+a • envelope)
  have hc : Continuous u := by unfold u; fun_prop
  have hm : Set.MapsTo u Sᶜ {v : Profile × Profile | avoids v.1 v.2} := by
    intro a ha
    refine ⟨?_,?_,?_⟩
    · simp [u,ZeroEnds,envelope_ends.1,envelope_ends.2]
    · simp [u,ZeroEnds,envelope_ends.1,envelope_ends.2,hq.1,hq.2]
    intro t he hh
    change envelope t * P.eval t.val = 0 at he
    change q t + a * envelope t = 0 at hh
    by_contra hn
    apply ha
    exact ⟨t,(mul_eq_zero.mp he).resolve_left hn,(div_eq_iff hn).mpr (by linarith)⟩
  have h := hm.closure hc (away S (hx.image _))
  simpa [u] using h

theorem dense_avoid {p q : Profile} (hp : ZeroEnds p) (hq : ZeroEnds q) :
    (p,q) ∈ closure {v : Profile × Profile | avoids v.1 v.2} := by
  let S := closure {v : Profile × Profile | avoids v.1 v.2}
  have hs : IsClosed {f | (f,q) ∈ S} :=
    isClosed_closure.preimage (continuous_id.prodMk continuous_const)
  apply principal hp (u := envelope) (fun _ => id) hs
  intro f
  apply nonzero_poly (S := {r | (envelope*r,q) ∈ S})
    (hs.preimage (continuous_const.mul continuous_id)) (fun P hP => avoid_poly P hP hq)

end QGCT.Continuum
