module

public import QGCT.Cycles.SparseRails

/-!
# Simultaneous routes use only the chosen literal of each active check
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Checks

variable {V Q : Type*}
variable {R : Rules α V Q} {b : V → Bool} {q r : Q} {v : V} {c e t : Bool}
  {x : Rail V Q} {d : Option V}

variable [Fintype V] [Fintype Q] {H : Q → Prop} {f : Q → Option V} {L : List Q}

omit [Fintype V] [Fintype Q] in
theorem sparse_choose (hp : ∀ q, H q → Pass R b q) :
    ∃ f, AllowedPorts R f ∧ Chooses R H b f := by
  have hw (q) : ∃ d : Option V, (∀ e, retained R (port q d e)) ∧
      (H q → ∃ v, d=some v ∧ R.accepts q v=some (b v)) := by
    by_cases hq : H q
    · obtain ⟨v,hv⟩ := hp q hq
      exact ⟨some v,fun e => by change R.accepts q v≠none; simp [hv],
        fun _ => ⟨v,rfl,hv⟩⟩
    exact ⟨none,fun _ => trivial,fun h => (hq h).elim⟩
  choose f hf using hw
  exact ⟨f,fun q => (hf q).1,fun q => (hf q).2⟩

theorem sparse_route (hb : Allowed R S b) (hp : ∀ q, H q → Pass R b q) :
    Carries S (sparse R) (active H) (start R) (stop R) := by
  obtain ⟨f,hf,he⟩ := sparse_choose hp
  have h₁ : Carries S [project (retained R) (junction R false)] (active H)
      (start R) (place R b f hf (fun _ => false)) := by
    apply Carries.single (place_injective _ _) (place_injective _ _)
    intro i _
    apply (project_tag _ _).mpr
    cases i with
    | inl v => exact junction_allowed hb v
    | inr q => exact junction_connect none (f q)
  have h₂ : Carries S ((body R (order Q)).map (project (retained R))) (active H)
      (place R b f hf (fun _ => false)) (place R b f hf (fun _ => true)) := by
    apply Carries.projected _ (body_respects _ _ _)
    have hh := body_route (S:=S) he order_nodup
    rw [show pending (order Q)=(fun _ => false) from funext fun q => by simp [pending]] at hh
    exact hh
  have h₃ : Carries S [project (retained R) (junction R true)] (active H)
      (place R b f hf (fun _ => true)) (stop R) := by
    apply Carries.single (place_injective _ _) (place_injective _ _)
    intro i _
    apply (project_tag _ _).mpr
    cases i with
    | inl v => exact junction_open
    | inr q => exact junction_connect (f q) none
  rw [sparse,stages,List.map_append,List.map_append]
  exact (h₁.append h₂).append h₃

end Checks

end Switching

end QGCT.Cycles
