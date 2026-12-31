module

public import QGCT.Tomography.Hyperplane

/-!
# Independent conjugation preserves every odd window
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Submodule

variable {I : Type*} (A : Experiment E) (b : Bool) (D : Submodule ℂ E)
    [D.HasOrthogonalProjection]

def twist : Experiment E :=
  let R := D.reflection.toLinearIsometry
  patch A b (R.comp ((A.op b).comp R)) (fun v => by
    change D.reflection (A.op b (D.reflection (D.reflection (A.op b (D.reflection v))))) = v
    rw [reflection_reflection,A.twice,reflection_reflection])

theorem twist_here (v : E) :
    (twist A b D).op b v = D.reflection (A.op b (D.reflection v)) := by
  unfold twist
  dsimp only
  rw [patch_here]
  rfl

theorem twist_other {c : Bool} (hc : c ≠ b) : (twist A b D).op c = A.op c :=
  by simp [twist,patch,hc]

variable {A D} {x : I → E} {L : ℕ}

theorem twist_state (hD : ball A x L ≤ D) :
    state (twist A b D) x L = state A x L := by
  suffices Follows (twist A b D) (state A x L) from trajectory this
  intro i w c hw
  change (twist A b D).op c (run A (x i) w) = A.op c (run A (x i) w)
  by_cases h : c = b
  · subst c
    rw [twist_here,reflection_mem_subspace_eq_self (hD (reached A x i w hw.le))]
    exact reflection_mem_subspace_eq_self (hD (reached A x i (b::w) hw))
  rw [twist_other _ _ _ h]

theorem twist_fits (hD : ball A x L ≤ D) :
    Fits (table A x) (2*L+1) (twist A b D) x := by
  apply read_double
  rw [twist_state b hD]
  have he := (fits A x (2*L+1)).paired
  refine ⟨he.1,?_⟩
  intro c i j
  rw [← he.2]
  by_cases h : c = b
  · subst c
    have hh (k : Index I L) : D.reflection (state A x L k) = state A x L k :=
      reflection_mem_subspace_eq_self (hD (reached A x _ _ k.2.property))
    rw [twist_here,hh j]
    have hp := D.reflection.inner_map_map (state A x L i) (A.op b (state A x L j))
    rwa [hh i] at hp
  rw [twist_other _ _ _ h]

theorem fixes_cross (h : ForcesThrough A x (2*L+1) (2*(L+1))) (hD : ball A x L ≤ D)
    (i j : Index I L) :
    ⟪A.op (!b) (state A x L i), D.reflection (A.op b (state A x L j))⟫_ℂ =
    ⟪A.op (!b) (state A x L i), A.op b (state A x L j)⟫_ℂ := by
  let B := twist A b D
  have hg := ((h B (twist_fits b hD)).base_eq le_rfl).trans
    ((fits A x (2*(L+1))).base_eq le_rfl).symm
  have he := congrArg (fun M => M (push (!b) i) (push b j)) hg
  change ⟪(twist A b D).op (!b) (state (twist A b D) x L i),
    (twist A b D).op b (state (twist A b D) x L j)⟫_ℂ = _ at he
  have hj : state A x L j ∈ D := hD (reached A x _ _ j.2.property)
  rw [twist_state b hD,twist_other A b D (show (!b) ≠ b by cases b <;> decide),
    twist_here,reflection_mem_subspace_eq_self hj] at he
  exact he

end QGCT.Tomography
