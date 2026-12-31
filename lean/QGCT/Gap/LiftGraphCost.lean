module

public import QGCT.Gap.LiftQuantifiers

/-!
# Quadratic shared-gate cost for every graph representative

Recognize the lower band and its event by bounded quantifiers.
The reflected copy handles the top band. One control bit suffices
to join the two tests because it is false throughout the lower
band and true throughout the top band.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

namespace Model

open Lift

variable {V I : Type} {G : V → V → Prop} [Fintype V] [Fintype I]
  (M : Model G I) {u : BitString (arity V I) → BitString (arity V I)}

def active (x : BitString (arity V I)) :=
  decide (M.small x) && (rest x || !(M.event Set.univ x))

theorem target_formula (x : BitString (arity V I)) :
    M.target x = (M.active x || (control x && !(M.active (mirror x)))) := by
  by_cases hx : M.small x
  · rw [M.target_low hx,M.small_control hx]
    simp [active,hx]
  by_cases hy : M.small (mirror x)
  · have hc : control x = true := by
      have hu : (!(control x)) = false := M.small_control hy
      simpa using hu
    have he : M.target x = !(M.target (mirror x)) := by rw [M.target_dual,Bool.not_not]
    rw [he,M.target_low hy,hc]
    simp [active,hx,hy]
  rw [M.target_mid hx hy]
  simp [active,hx,hy]

theorem small_gates (hu : Simple u) :
    Synthesis interpretation (inputs (arity V I)) {fun x => decide (M.small (u x))}
      ((3*arity V I+2)*Fintype.card V+1) := by
  have hs := exists_gate (fun v x => u x ≤ M.block v true false)
    (fun v => hu.upper (M.block v true false))
  refine Synthesis.mono hs Set.Subset.rfl ?_ le_rfl
  apply Set.singleton_subset_iff.mpr
  exact Set.mem_singleton_iff.mpr (funext fun x => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; rfl))

theorem event_gates (hu : Simple u) :
    Synthesis interpretation (inputs (arity V I)) {fun x => M.event Set.univ (u x)}
      ((3*arity V I+2)*Fintype.card V+1) := by
  have hs := exists_gate (fun v x => M.block v false false ≤ u x)
    (fun v => hu.lower (M.block v false false))
  refine Synthesis.mono hs Set.Subset.rfl ?_ le_rfl
  apply Set.singleton_subset_iff.mpr
  exact Set.mem_singleton_iff.mpr (funext fun x => Bool.eq_iff_iff.mpr (by simp [event]))

theorem rest_gates (hu : Simple u) :
    Synthesis interpretation (inputs (arity V I)) {fun x => rest (u x)} (2*Fintype.card V+1) := by
  let j := fun v : V => idx (V := V) (I := I) (some (.inr (.inr (.inl v))))
  have hs := exists_gate (c := 1) (fun v x => u x (j v) = true) (fun v =>
    by simpa [Lift.feasible] using hu (j v))
  refine Synthesis.mono hs Set.Subset.rfl ?_ le_rfl
  apply Set.singleton_subset_iff.mpr
  exact Set.mem_singleton_iff.mpr (funext fun x => Bool.eq_iff_iff.mpr (by simp [rest,j]))

theorem active_gates (hu : Simple u) :
    Synthesis interpretation (inputs (arity V I)) {fun x => M.active (u x)}
      ((6*arity V I+6)*Fintype.card V+6) := by
  apply ((M.small_gates hu).and ((rest_gates hu).or (M.event_gates hu).not)).mono
    Set.Subset.rfl Set.Subset.rfl
  exact le_of_eq (by ring)

theorem target_gates :
    Synthesis interpretation (inputs (arity V I)) {M.target}
      ((12*arity V I+12)*Fintype.card V+15) := by
  have hc : Synthesis interpretation (inputs (arity V I)) {control} 0 :=
    Synthesis.of_mem ⟨idx none,rfl⟩
  refine ((M.active_gates (id_simple _)).or (hc.and (M.active_gates (mirror_simple _)).not)).mono
    Set.Subset.rfl ?_ (le_of_eq (by ring))
  exact Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mpr (funext M.target_formula))

theorem target_cost :
    poolCost {M.target} ≤ 5*(arity V I+1)^2 + 15 := by
  apply (cost_from_inputs M.target_gates).trans
  rw [arity_eq]
  nlinarith

end Model

end QGCT.Gap.Slices.Colors
