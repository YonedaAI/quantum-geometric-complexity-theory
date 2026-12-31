module

public import QGCT.Quantum.TensorGates
public import Mathlib.Analysis.Matrix.Order

/-!
# Exact local measurements of an arbitrary shared ensemble

A finite ensemble is represented by unnormalized pure components of
total squared norm one. An exact zero or one probability forces every
nonzero component into the same eigenspace. The output effect is a
positive contraction on the right register. It is transposed in the
amplitude-matrix convention, since right basis labels index columns.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder

namespace QGCT.Quantum.TensorCut

variable {X Y A B C D T J : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype T] [Fintype J]

def mass (M : Matrix A B ℂ) : ℝ := (trace (Mᴴ * M)).re

def rightBorn (M : Matrix A B ℂ) (E : Matrix B B ℂ) : ℝ :=
  (trace (M * Eᵀ * Mᴴ)).re

lemma born_nonneg (M : Matrix A B ℂ) {E : Matrix B B ℂ} (hE : E.PosSemidef) :
    0 ≤ rightBorn M E :=
  (Complex.nonneg_iff.mp (hE.transpose.mul_mul_conjTranspose_same M).trace_nonneg).1

lemma born_zero {M : Matrix A B ℂ} {E : Matrix B B ℂ} (hE : E.PosSemidef)
    (h : rightBorn M E = 0) : M * Eᵀ = 0 := by
  classical
  have ht : trace (M * Eᵀ * Mᴴ) = 0 :=
    Complex.ext h (Complex.nonneg_iff.mp (hE.transpose.mul_mul_conjTranspose_same M).trace_nonneg).2.symm
  let L := CFC.sqrt Eᵀ
  have hl : L * L = Eᵀ := CFC.sqrt_mul_sqrt_self _ hE.transpose.nonneg
  have hh : Lᴴ = L := (CFC.sqrt_nonneg Eᵀ).posSemidef.isHermitian.eq
  have hz : M * L = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by
    rw [conjTranspose_mul,hh,← Matrix.mul_assoc,Matrix.mul_assoc M,hl]
    exact ht)
  rw [← hl,← Matrix.mul_assoc,hz,Matrix.zero_mul]

lemma born_complement [DecidableEq B] (M : Matrix A B ℂ) (E : Matrix B B ℂ) :
    rightBorn M (1-E) = mass M - rightBorn M E := by
  unfold rightBorn mass
  rw [transpose_sub,transpose_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub,
    trace_mul_comm M,Complex.sub_re]

theorem ensemble_zero (M : J → Matrix A B ℂ) {E : Matrix B B ℂ} (hE : E.PosSemidef)
    (h : ∑ j, rightBorn (M j) E = 0) (j : J) : M j * Eᵀ = 0 :=
  born_zero hE ((sum_eq_zero_iff_of_nonneg (fun i _ => born_nonneg (M i) hE)).mp h j (mem_univ j))

theorem ensemble_exact [DecidableEq B] (M : J → Matrix A B ℂ)
    (hn : ∑ j, mass (M j) = 1) {E : Matrix B B ℂ}
    (hE : E.PosSemidef) (hF : (1-E).PosSemidef) (b : Bool)
    (h : ∑ j, rightBorn (M j) E = if b then 1 else 0) (j : J) :
    M j * Eᵀ = (if b then (1 : ℂ) else 0) • M j := by
  cases b
  · simpa using ensemble_zero M hE h j
  have hc : ∑ i, rightBorn (M i) (1-E) = 0 := by
    simp_rw [born_complement]
    rw [sum_sub_distrib,hn,h]
    simp
  have hz := ensemble_zero M hF hc j
  rw [transpose_sub,transpose_one,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz
  simpa using hz.symm

variable [DecidableEq D]

theorem Section.exact_rank [Fintype X] [Fintype Y]
    (U : Section ℂ X Y A B C D T) (hU : U.Preserves)
    (M : J → Matrix A B ℂ) (hn : ∑ j, mass (M j) = 1)
    (E : Y → Matrix D D ℂ) (hE : ∀ y, (E y).PosSemidef ∧ (1-E y).PosSemidef)
    (f : X → Y → Bool)
    (h : ∀ x y, ∑ j, rightBorn (U.act x y (M j)) (E y) = if f x y then 1 else 0) :
    (Matrix.of (fun x y => if f x y then (1 : ℂ) else 0)).rank ≤ Fintype.card T ^ 2 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, M j ≠ 0 := by
    by_contra! hz
    simp [hz,mass] at hn
  let V := Section.pair (fun _ : X => (1 : Matrix C C ℂ)) (fun y => (E y)ᵀ)
  rw [← mul_one (Fintype.card T ^ 2), ← Fintype.card_unit]
  apply U.observable_rank hU hj V
  intro x y
  have hx : ∑ i, mass (U.act x y (M i)) = 1 := by
    simp only [mass] at hn ⊢
    simp_rw [hU x y]
    exact hn
  unfold V
  rw [Section.pair_act,Matrix.one_mul]
  exact ensemble_exact _ hx (hE y).1 (hE y).2 _ (h x y) j

end QGCT.Quantum.TensorCut
