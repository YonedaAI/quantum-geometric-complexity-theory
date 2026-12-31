module

public import QGCT.Rotor.Remove

/-!
# A Parseval decomposition adapted to an isometry
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (T : E →ₗᵢ[ℂ] E) [FiniteDimensional ℂ E]

theorem direction (F : Submodule ℂ E) (hf : ∀ v ∈ F, T v ∈ F) (h : F ≠ ⊥) :
    ∃ u ∈ F, ∃ z : Circle, ‖u‖ = 1 ∧ T u = (z:ℂ) • u := by
  let : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr h
  let A : End ℂ F := T.toLinearMap.restrict hf
  obtain ⟨μ,hμ⟩ := A.exists_eigenvalue
  obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
  have he : T v.val = μ • v.val := congrArg Subtype.val hv.apply_eq_smul
  have hn : v.val ≠ 0 := fun hh => hv.2 (Subtype.ext hh)
  have hu : ‖μ‖ = 1 := by
    have hh := congrArg (fun x => ‖x‖) he
    rw [T.norm_map,norm_smul] at hh
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) (hh.symm.trans (one_mul _).symm)
  refine ⟨(‖v.val‖:ℂ)⁻¹ • v.val,F.smul_mem _ v.property,
    ⟨μ,mem_sphere_zero_iff_norm.mpr hu⟩,norm_smul_inv_norm hn,?_⟩
  rw [map_smul,he,smul_comm]

theorem decompose (F : Submodule ℂ E) (hf : ∀ v ∈ F, T v ∈ F) :
    ∃ (n : ℕ) (u : Fin n → E) (z : Fin n → Circle),
      (∀ i, u i ∈ F) ∧ (∀ i, T (u i) = (z i:ℂ) • u i) ∧
      ∀ v ∈ F, (∑ i, ‖⟪u i,v⟫_ℂ‖^2) = ‖v‖^2 := by
  induction F using WellFounded.induction
      (measure (fun F : Submodule ℂ E => finrank ℂ F)).wf with
  | h F ih =>
    by_cases h : F = ⊥
    · refine ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
      intro v hv
      have hv' : v = 0 := by simpa [h] using hv
      simp [hv']
    obtain ⟨u,hu,t,hn,ht⟩ := direction T F hf h
    have hl := rest_lt hu hn
    obtain ⟨n,w,z,hm,he,hp⟩ :=
      ih (rest F u) (Submodule.finrank_lt_finrank_of_lt hl) (restricts T hf ht)
    refine ⟨n+1,Fin.cons u w,Fin.cons t z,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hu
      | succ j => simpa only [Fin.cons_succ] using hl.le (hm j)
    · intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ j => simpa only [Fin.cons_succ] using he j
    intro v hv
    rw [Fin.sum_univ_succ,Fin.cons_zero]
    have h₁ := hp _ (residual hu hn hv)
    simp only [remaining (hm _)] at h₁
    simp only [Fin.cons_succ,h₁]
    exact norm_residual hn v

theorem frame :
    ∃ (n : ℕ) (u : Fin n → E) (z : Fin n → Circle),
      (∀ i, T (u i) = (z i:ℂ) • u i) ∧
      ∀ v, (∑ i, ‖⟪u i,v⟫_ℂ‖^2) = ‖v‖^2 := by
  obtain ⟨n,u,z,_,he,hp⟩ := decompose T ⊤ (by simp)
  exact ⟨n,u,z,he,fun v => hp v trivial⟩

end QGCT.Rotor
