module

public import QGCT.Masking.QueryClassicalLinear

/-!
# The path estimate with no oracle norm penalty

For arbitrary interleaved unitaries, the matrix-element estimate
charges only their column one-norms. Each oracle call reads the
addresses of both current basis states on one adaptive path, then
continues with the corresponding two columns.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum
open Cslib.Quantum (ket norm_ket)
open scoped Classical

namespace Coherent.ClassicalPath

open Cycles (Policy Controlled)

variable {n t : ℕ} {Z : Type} [Fintype Z]
    {U : Gates n Z} {B : ℕ → ℝ} {A : Module.End ℂ (Space n Z)}

def evolve (U : Gates n Z) (t : ℕ) (f : BooleanFunction n) : Module.End ℂ (Space n Z) where
  toFun x := queryRun x U (bitOracle _ f) t
  map_add' x y := by induction t <;> simp [queryRun, *]
  map_smul' c x := by induction t <;> simp [queryRun, *]

theorem first (U : Gates n Z) (t : ℕ) (f : BooleanFunction n) (x : Space n Z) :
    evolve U (t+1) f x =
      evolve (fun j => U (j+1)) t f (U 0 (bitOracle _ f x)) := by
  change queryRun _ _ _ _ = queryRun _ _ _ _
  induction t with
  | zero => rfl
  | succ t ih => rw [queryRun,ih]; rfl

theorem two_read (a b : BitString n) {C : ℝ}
    {F : Bool → Bool → BooleanFunction n → ℂ} (h : ∀ i j, PathBound (2*t) C (F i j)) :
    PathBound (2*(t+1)) C (fun f => F (f a) (f b) f) := by
  rw [Nat.mul_succ]
  exact PathBound.choose a (G := fun i f => F i (f b) f)
    (fun i => PathBound.choose b (h i))

def volume (B : ℕ → ℝ) (t : ℕ) := (∏ j ∈ range t, B j)^2

theorem volume_nonneg (B : ℕ → ℝ) (t : ℕ) : 0 ≤ volume B t := sq_nonneg _

theorem volume_step (B : ℕ → ℝ) (t : ℕ) :
    volume B (t+1) = B 0 * B 0 * volume (fun j => B (j+1)) t := by
  rw [volume,prod_range_succ',mul_pow,volume,sq (B 0),mul_comm]

variable [DecidableEq Z]

theorem column_mass (h : Controlled U B (t+1)) (i : Wire n Z) :
    mass (U 0 (ket i)) ≤ B 0 := by
  have hh : mass (U 0 (EuclideanSpace.basisFun _ ℂ i)) ≤ B 0 := (h 0 (Nat.succ_pos _)).2 i
  rw [EuclideanSpace.basisFun_apply] at hh
  exact hh

omit [DecidableEq Z] in
theorem budget (ha : ∀ v, ‖A v‖ ≤ ‖v‖) (h : Controlled U B t) (x y : Space n Z) :
    PathBound (2*t) (mass x * mass y * volume B t)
      (fun f => inner ℂ (evolve U t f x) (A (evolve U t f y))) := by
  induction t generalizing x y U B with
  | zero =>
    apply PathBound.pair (volume_nonneg B 0) (evolve U 0) (fun f => A.comp (evolve U 0 f)) _ x y
    intro i j
    apply PathBound.const (z := inner ℂ (ket i) (A (ket j)))
    apply (norm_inner_le_norm ..).trans
    simpa [norm_ket,volume] using ha (ket j)
  | succ t ih =>
    let D := fun j => B (j+1)
    let V := fun j => U (j+1)
    have hv : Controlled V D t := fun j hj => h (j+1) (Nat.succ_lt_succ hj)
    apply PathBound.pair (volume_nonneg B (t+1)) (evolve U (t+1))
      (fun f => A.comp (evolve U (t+1) f)) _ x y
    intro i j
    let X := fun b => U 0 (ket (update i b))
    let Y := fun b => U 0 (ket (update j b))
    let F := fun b c f => inner ℂ (evolve V t f (X b)) (A (evolve V t f (Y c)))
    have hh (b c) : PathBound (2*t) (volume B (t+1)) (F b c) := by
      apply (ih hv (X b) (Y c)).weaken
      rw [volume_step]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (column_mass h _) (column_mass h _) (mass_nonneg _) (h 0 (Nat.succ_pos _)).1)
        (volume_nonneg ..)
    simp only [LinearMap.comp_apply,first,oracle]
    exact two_read i.1.1 j.1.1 hh

end Coherent.ClassicalPath

end QGCT.Masking
