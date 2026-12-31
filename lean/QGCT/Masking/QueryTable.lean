module

public import QGCT.Masking.QueryBoundary
public import QGCT.Quantum.QuerySimulation

/-!
# Quantum experiments on explicitly indexed truth tables

Any bijection of the table positions with input coordinates transports
the original bit-query model, including every intermediate unitary and
the final effect, to an experiment on Boolean tables.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent.Table

variable {n m t : ℕ} (e : BitString n ≃ Fin m) {Z : Type} [Fintype Z]

def encode : BooleanFunction n ≃ BitString m where
  toFun f i := f (e.symm i)
  invFun x a := x (e a)
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp

def basis (Z : Type) [Fintype Z] : Space n Z ≃ₗᵢ[ℂ] QuerySpace (Fin m) Z :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((e.prodCongr (Equiv.refl Z)).prodCongr (Equiv.refl Bool))

theorem basis_oracle (f : BooleanFunction n) (v : Space n Z) :
    basis e Z (bitOracle Z f v) = bitOracle Z (encode e f) (basis e Z v) := by
  apply PiLp.ext
  rintro ⟨⟨i,z⟩,b⟩
  rfl

variable (B : BitAlgorithm m Z)

def effect : Module.End ℂ (Space n Z) :=
  (basis e Z).symm.toLinearEquiv.toLinearMap.comp
    (B.effect.comp (basis e Z).toLinearEquiv.toLinearMap)

theorem effect_intertwine (v : Space n Z) :
    basis e Z (effect e B v) = B.effect (basis e Z v) :=
  (basis e Z).apply_symm_apply _

theorem effect_prob (v : Space n Z) :
    prob (effect e B) v = prob B.effect (basis e Z v) := by
  unfold prob
  rw [← (basis e Z).inner_map_map v (effect e B v),effect_intertwine]

def experiment (t : ℕ) : Experiment n t where
  Z := Z
  x := (basis e Z).symm B.start
  unit := by rw [LinearIsometryEquiv.norm_map,B.start_unit]
  U i := ((basis e Z).trans (B.gates i)).trans (basis e Z).symm
  A := effect e B
  symm := by
    intro x y
    rw [← (basis e Z).inner_map_map (effect e B x) y,
      ← (basis e Z).inner_map_map x (effect e B y),effect_intertwine,effect_intertwine]
    exact B.symmetric _ _
  effect := fun v => by
    rw [effect_prob]
    simpa only [LinearIsometryEquiv.norm_map] using B.bounded (basis e Z v)

theorem run (f : BooleanFunction n) (u : ℕ) :
    basis e Z (queryRun (experiment e B t).x (experiment e B t).U (bitOracle Z f) u) =
      queryRun B.start B.gates (bitOracle Z (encode e f)) u := by
  induction u with
  | zero => exact (basis e Z).apply_symm_apply _
  | succ u ih =>
    change basis e Z ((basis e Z).symm (B.gates u (basis e Z (bitOracle Z f
      (queryRun (experiment e B t).x (experiment e B t).U (bitOracle Z f) u))))) =
        B.gates u (bitOracle Z (encode e f) (queryRun B.start B.gates
          (bitOracle Z (encode e f)) u))
    rw [LinearIsometryEquiv.apply_symm_apply,basis_oracle,ih]

theorem accept (f : BooleanFunction n) :
    (experiment e B t).accept f = B.accept t (encode e f) := by
  change prob (effect e B) (queryRun _ _ (bitOracle Z f) t) = _
  rw [effect_prob,run]
  rfl

end Coherent.Table

end QGCT.Masking
