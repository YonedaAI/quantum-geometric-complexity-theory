module

public import QGCT.Masking.QueryPadding
public import QGCT.Masking.QueryRotation

/-!
# Coherent control of different rotation counts

A branch that stops rotating still executes the forward and reverse
words, omitting both reflections. Its contribution to the oracle
count is therefore the same as on a rotating branch.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n t T : ℕ} {Z J : Type*} [Fintype Z] [Fintype J]
    {U : BooleanFunction n → Gate (Space n Z)} {P : Module.End ℂ (Space n Z)}
    {x : Space n Z}

theorem Word.control (hw : Word (bitOracle Z) t U) (hp : P.IsSymmetricProjection)
    (x : Space n Z) (b : J → Prop) [DecidablePred b] :
    branches (t+t) (fun j h =>
      if b j then Coherent.rotate x (conjugateFlip hp (U h)) else ident _) := by
  let M (j : J) := if b j then flip hp else ident _
  let D (j : J) := if b j then reflectRay x else ident _
  have he : (fun j h => (((U h).trans (M j)).trans (U h).symm).trans (D j)) =
      (fun j h => if b j then Coherent.rotate x (conjugateFlip hp (U h)) else ident _) := by
    funext j h
    by_cases hj : b j
    · simp only [M,D,hj,ite_true]; rfl
    apply LinearIsometryEquiv.ext
    intro v
    simp [M,D,hj,ident]
  rw [← he]
  intro k v h
  exact branches.append (branches.append (branches.append (hw.parallel J) (branches.fixed M))
    ((hw.inverse (xor_involutive Z)).parallel J)) (branches.fixed D) v h

def superpose (hp : P.IsSymmetricProjection) (U : BooleanFunction n → Gate (Space n Z))
    (x : Space n Z) (w : J → ℝ) (r : J → ℕ) (h : BooleanFunction n) :=
  pack fun j => (w j:ℂ) • turns x (conjugateFlip hp (U h)) (r j)

theorem Word.iterate (hw : Word (bitOracle Z) t U) (hp : P.IsSymmetricProjection)
    (hx : ‖x‖ = 1) (ha : Waits x) {w : J → ℝ} (hw' : ∑ j, w j ^ 2 = 1)
    (r : J → ℕ) (l k : ℕ) :
    Reaches (bitOracle (Z × J)) (k + l*(t+t))
      (superpose hp U x w (fun j => min l (r j))) := by
  induction l with
  | zero =>
    simp only [zero_mul,add_zero,zero_min]
    exact (ha.mix w).reaches (mix_norm hw' hx) k
  | succ l ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    have hh := hw.control hp x (fun j => l < r j)
      (fun h j => (w j:ℂ) • turns x (conjugateFlip hp (U h)) (min l (r j))) ih
    unfold superpose
    convert hh using 1
    funext h
    apply congrArg pack
    funext j
    dsimp only
    by_cases hr : l < r j
    · rw [ite_eq_left hr,map_smul,min_eq_left hr.le,
        min_eq_left hr,turns]
    rw [ite_eq_right hr,min_eq_right (le_of_not_gt hr),
      min_eq_right (by omega : r j ≤ l+1)]
    rfl

theorem Word.power_family (hw : Word (bitOracle Z) t U) (hp : P.IsSymmetricProjection)
    (hx : ‖x‖ = 1) (ha : Waits x) {w : J → ℝ} (hw' : ∑ j, w j ^ 2 = 1)
    {r : J → ℕ} {l : ℕ} (hr : ∀ j, r j ≤ l) (hT : l*(t+t) ≤ T) :
    Reaches (bitOracle (Z × J)) T (superpose hp U x w r) := by
  have hh := hw.iterate hp hx ha hw' r l (T-l*(t+t))
  rw [Nat.sub_add_cancel hT,show (fun j => min l (r j)) = r from funext
    (fun j => min_eq_right (hr j))] at hh
  exact hh

theorem Word.power (hw : Word (bitOracle Z) t U) (hp : P.IsSymmetricProjection)
    (hx : ‖x‖ = 1) (ha : Waits x) (l : ℕ) (hT : l*(t+t) ≤ T) :
    Reaches (bitOracle Z) T (fun h => turns x (conjugateFlip hp (U h)) l) := by
  suffices ∀ k, Reaches (bitOracle Z) (k+l*(t+t))
      (fun h => turns x (conjugateFlip hp (U h)) l) by
    simpa only [Nat.sub_add_cancel hT] using this (T-l*(t+t))
  intro k
  induction l with
  | zero => simpa [turns] using ha.reaches hx k
  | succ l ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (hw.rotate (xor_involutive Z) hp x).reaches (ih (by nlinarith))

end Coherent

end QGCT.Masking
