module

public import QGCT.BooleanSemantics.Layers
public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.SingleCycle

/-!
# Hamiltonian existence versus exact recognition

A directed input contains a spanning cycle if it contains a permutation matrix of a
single cycle. Up to Hamming weight `m` this is equivalent to being exactly such a
matrix. Thus the two multilinear extensions share the Hamiltonian cycle polynomial
as their lowest layer. At weight and degree `m + 1` they already differ for `m ≥ 2`.

We use the row-major indexing, permutation convention (including orders zero and
one), exact predicate and generic Hamiltonian polynomial of CSLib Frontier.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Finset MvPolynomial Equiv
open Cslib.BitString (bitVal bitPoint multilinearExtension)
open Cslib.Circuits.IncidenceCNF (cycleFn homogeneousComponent_cycleFn)
open Cslib.Circuits.Arithmetic (genericMatrix)
open Cslib.ForMathlib.Equiv.Perm (matrixBits card_matrixBits matrixBits_finProdFinEquiv)

/-- A directed graph is accepted when its edge set contains a spanning cycle. -/
def directedHamiltonian (m : ℕ) : (Fin (m * m) → Bool) → Bool :=
  upward (cycleFn m)

/-- The upward closure really tests for all arcs of one cycle. Extra arcs are unrestricted. -/
theorem directedHamiltonian_iff {m : ℕ} {x : Fin (m * m) → Bool} :
    directedHamiltonian m x = true ↔ ∃ σ : Perm (Fin m), σ.IsCycleOn Set.univ ∧
      ∀ i, x (finProdFinEquiv (i, σ i)) = true := by
  simp only [directedHamiltonian, upward_iff, cycleFn, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hsub⟩
    exact ⟨σ, hσ, fun i => mem_ones.mp (hsub (by simp))⟩
  · rintro ⟨σ, hσ, hx⟩
    refine ⟨matrixBits σ, ⟨σ, hσ, rfl⟩, ?_⟩
    intro k hk
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [mem_ones, matrixBits_finProdFinEquiv, decide_eq_true_eq] at hk
    exact mem_ones.mpr (hk ▸ hx i)

theorem cycleFn_uniform (m : ℕ) : Uniform (cycleFn m) m := by
  intro x hx
  simp only [cycleFn, decide_eq_true_eq] at hx
  obtain ⟨σ, _, rfl⟩ := hx
  exact card_matrixBits σ

theorem exists_cycleFn (m : ℕ) : ∃ x, cycleFn m x = true := by
  obtain ⟨σ, hσ, _⟩ := Finset.exists_cycleOn (univ : Finset (Fin m))
  rw [Finset.coe_univ] at hσ
  refine ⟨matrixBits σ, ?_⟩
  simp only [cycleFn, decide_eq_true_eq]
  exact ⟨σ, hσ, rfl⟩

theorem directedHamiltonian_eq_cycleFn {m : ℕ} (x : Fin (m * m) → Bool)
    (hx : (ones x).card ≤ m) : directedHamiltonian m x = cycleFn m x :=
  (cycleFn_uniform m).upward_eq x hx

variable (R : Type*) [CommRing R]

/-- The two semantic jets agree through degree `m`. -/
theorem directedHamiltonian_components (m : ℕ) :
    ∀ n ≤ m, homogeneousComponent n (multilinearExtension fun x => bitVal R (directedHamiltonian m x)) =
      homogeneousComponent n (multilinearExtension fun x => bitVal R (cycleFn m x)) :=
  (cycleFn_uniform m).upward_components R

theorem directedHamiltonian_component_below {m n : ℕ} (h : n < m) :
    homogeneousComponent n (multilinearExtension fun x => bitVal R (directedHamiltonian m x)) = 0 :=
  (directedHamiltonian_components R m n h.le).trans ((cycleFn_uniform m).component_below R h)

/-- The lowest semantic layer of directed Hamiltonian existence is the Hamiltonian
cycle polynomial over any commutative ring, including in characteristic two. -/
theorem homogeneousComponent_directedHamiltonian (m : ℕ) :
    homogeneousComponent m (multilinearExtension fun x => bitVal R (directedHamiltonian m x)) =
      (genericMatrix R m).hamiltonianCycleSum :=
  (directedHamiltonian_components R m m le_rfl).trans (homogeneousComponent_cycleFn R m)

/-- The same layer is recovered by grouping equal supports of *any* representative. -/
theorem homogeneousComponent_of_computes_directedHamiltonian {m : ℕ}
    (p : MvPolynomial (Fin (m * m)) R)
    (hp : ∀ x, eval (bitPoint x) p = bitVal R (directedHamiltonian m x)) :
    homogeneousComponent m (multilinearize p) = (genericMatrix R m).hamiltonianCycleSum := by
  rw [multilinearize_eq_extension, funext hp, homogeneousComponent_directedHamiltonian]

/-- Every exact cycle has coefficient one in the Hamiltonian polynomial. -/
theorem hamiltonianCycleSum_coeff_one {m : ℕ} {x : Fin (m * m) → Bool} (hx : cycleFn m x = true) :
    (genericMatrix R m).hamiltonianCycleSum.coeff (squarefreeExp (ones x)) = 1 := by
  rw [← homogeneousComponent_cycleFn, coeff_homogeneousComponent, degree_squarefreeExp,
    cycleFn_uniform m x hx, ite_eq_left rfl, coeff_at_minimum_weight, hx]
  · simp
  · intro y hy
    have hno : cycleFn m y = false :=
      Bool.eq_false_iff.mpr fun h => hy.ne ((cycleFn_uniform m y h).trans (cycleFn_uniform m x hx).symm)
    simp [hno]

theorem hamiltonianCycleSum_ne_zero [Nontrivial R] (m : ℕ) :
    (genericMatrix R m).hamiltonianCycleSum ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_cycleFn m
  have hc := hamiltonianCycleSum_coeff_one R hx
  intro h
  rw [h] at hc
  exact zero_ne_one hc

/-- Sharpness of the shared layer. For every order at least two, the very next
homogeneous components disagree over every nontrivial commutative ring. -/
theorem directedHamiltonian_component_succ_ne [Nontrivial R] {m : ℕ} (hm : 2 ≤ m) :
    homogeneousComponent (m + 1) (multilinearExtension fun x => bitVal R (directedHamiltonian m x)) ≠
      homogeneousComponent (m + 1) (multilinearExtension fun x => bitVal R (cycleFn m x)) :=
  (cycleFn_uniform m).upward_component_succ_ne R (exists_cycleFn m)
    (by rw [Fintype.card_fin]; exact Nat.lt_mul_self_iff.mpr hm)

end QGCT.BooleanSemantics
