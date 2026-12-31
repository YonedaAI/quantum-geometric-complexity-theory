module

public import QGCT.Factorization.Width
public import Mathlib.Topology.Instances.Matrix

/-!
# Attainment for all continuous losses with simultaneous norm and rank budgets
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {I J : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {r : ℕ} {B : ℝ} {A : Matrix I J ℝ}

abbrev Factors (I J : Type) (r : ℕ) := (I → Vectors (Fin r)) × (J → Vectors (Fin r))

def assemble (p : Factors I J r) : Matrix I J ℝ :=
  Matrix.of fun i j => ⟪p.1 i, p.2 j⟫

theorem continuous_assemble : Continuous (assemble (I:=I) (J:=J) (r:=r)) := by
  apply continuous_matrix
  intro i j
  simp only [assemble, Matrix.of_apply]
  fun_prop

def vectors (I : Type) (r : ℕ) (B : ℝ) : Set (I → Vectors (Fin r)) :=
  {x | ∀ i, x i ∈ Metric.closedBall 0 (Real.sqrt B)}

theorem vectors_compact : IsCompact (vectors I r B) :=
  isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)

theorem vectors_iff (hb : 0 ≤ B) (u : I → Vectors (Fin r)) :
    u ∈ vectors I r B ↔ ∀ i, ‖u i‖^2 ≤ B := by
  simp only [vectors, Set.mem_ofPred, Metric.mem_closedBall, dist_zero_right,
    Real.le_sqrt (norm_nonneg _) hb]

variable [Fintype I] [Finite J]

def feasible (I J : Type) [Fintype I] (r : ℕ) (B : ℝ) :=
  {A : Matrix I J ℝ | A.rank ≤ r ∧ Budget A B}

theorem image_eq (hb : 0 ≤ B) :
    assemble '' (vectors I r B ×ˢ vectors J r B) = feasible I J r B := by
  ext A
  change _ ↔ (A.rank ≤ r ∧ Budget A B)
  rw [joint_iff]
  constructor
  · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
    exact ⟨u,v,fun _ _ => rfl, (vectors_iff hb u).mp hu, (vectors_iff hb v).mp hv⟩
  rintro ⟨u,v,he,hu,hv⟩
  exact ⟨(u,v), ⟨(vectors_iff hb u).mpr hu, (vectors_iff hb v).mpr hv⟩,
    Matrix.ext (fun i j => he i j)⟩

theorem feasible_compact (hb : 0 ≤ B) : IsCompact (feasible I J r B) := by
  rw [← image_eq hb]
  exact (vectors_compact.prod vectors_compact).image continuous_assemble

theorem feasible_nonempty (hb : 0 ≤ B) : (feasible I J r B).Nonempty := by
  rw [← image_eq hb]
  have hz (K : Type) : (0 : K → Vectors (Fin r)) ∈ vectors K r B := by
    rw [vectors_iff hb]
    simp [hb]
  exact ⟨assemble ((0,0) : Factors I J r), Set.mem_image_of_mem _ ⟨hz I,hz J⟩⟩

theorem minimize (hb : 0 ≤ B) {L : Matrix I J ℝ → ℝ} (hc : Continuous L) :
    ∃ t, IsLeast (L '' feasible I J r B) t := by
  obtain ⟨X,hX,h⟩ := (feasible_compact hb (r:=r)).exists_isMinOn
    (feasible_nonempty hb) hc.continuousOn
  refine ⟨L X, Set.mem_image_of_mem _ hX, ?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact h hY
end QGCT.Factorization
