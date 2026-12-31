module

public import QGCT.Continuum.Directions
public import Mathlib.Topology.UniformSpace.Dini

/-!
# Continuous two-gate programs on the entire parameter interval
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

abbrev Site := Set.Icc (0:ℝ) 1
abbrev Board := C(Site,Spin)
abbrev Profile := C(Site,ℝ)
abbrev ComplexProfile := C(Site,ℂ)

def left : Site := ⟨0,by simp⟩

def right : Site := ⟨1,by simp⟩

def D : Board := ContinuousMap.const _ tick

def B : Board := ⟨fun t => reflect t.val,reflect_continuous.comp continuous_subtypeVal⟩

def programs := Submonoid.closure ({D,B} : Set Board)
def closed := programs.topologicalClosure

@[simp] theorem D_apply (t : Site) : D t = tick := rfl

@[simp] theorem B_apply (t : Site) : B t = reflect t.val := rfl

theorem t_bound (t : Site) : |t.val| ≤ 1 := by rw [abs_of_nonneg t.property.1]; exact t.property.2

theorem motion : D ∈ programs := Submonoid.subset_closure (by simp)

theorem mirror : B ∈ programs := Submonoid.subset_closure (by simp)

theorem reverse_D : star D = D^5 := by ext1 x; exact inverse_tick

theorem reverse_B : star B = B := by ext1 x; exact reflect_self _

theorem D_unit : D ∈ unitary Board := by
  constructor
  · ext1 x; exact tick_unitary
  ext1 x; exact other tick_unitary

theorem B_unit : B ∈ unitary Board := by
  constructor
  · ext1 x; exact reflect_unitary (t_bound x)
  ext1 x; exact other (reflect_unitary (t_bound x))

variable {X Y : Board}

theorem reverse_program (hx : X ∈ programs) : star X ∈ programs := by
  unfold programs at hx
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl|hx
    · rw [reverse_D]
      exact programs.pow_mem motion _
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [reverse_B]
    exact mirror
  | one => rw [star_one]; exact programs.one_mem
  | mul x y _ _ hx hy => rw [star_mul]; exact programs.mul_mem hy hx

theorem admissible (hx : X ∈ programs) : X ∈ closed :=
  Submonoid.le_topologicalClosure _ hx

theorem closed_set : IsClosed (closed : Set Board) := programs.isClosed_topologicalClosure

theorem reverse (hx : X ∈ closed) : star X ∈ closed :=
  map_mem_closure continuous_star (show X ∈ closure (programs : Set Board) from hx)
    (fun _ h => reverse_program h)

theorem valid (hx : X ∈ closed) : X ∈ unitary Board := by
  have hu : IsClosed (unitary Board : Set Board) := by
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have hh : programs ≤ unitary Board := by
    apply Submonoid.closure_le.mpr
    rintro x (rfl|h)
    · exact D_unit
    obtain rfl := Set.mem_singleton_iff.mp h
    exact B_unit
  exact closure_minimal (s := (programs : Set Board)) hh hu hx

theorem stable : Stable closed where
  closed := closed_set
  bound := fun _ h => norm_le_one_of_mem_unitary (valid h)
  reverse := fun _ h => ⟨_,reverse h,(valid h).1⟩

end QGCT.Continuum
