module

public import QGCT.Transfer.Phase
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Equations on left-right matrix orbits

An orbit is tested against all multivariate polynomial equations in
the matrix entries. Perturbing a multiplier by a scalar matrix avoids
its finite spectrum, so vanishing on the group orbit extends to every
pair of possibly singular multipliers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix MvPolynomial Filter Topology

namespace QGCT.GeometricComplexity.Orbit
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Equation (I : Type*) := MvPolynomial (I × I) ℂ

def atMatrix (A : Matrix I I ℂ) : Equation I →+* ℂ :=
  eval (fun ij => A ij.1 ij.2)

def Vanishes (p : Equation I) (A : Matrix I I ℂ) : Prop :=
  ∀ U V : GL I ℂ, atMatrix (U.val * A * V.val) p = 0

/-- Zariski closure of a union of left-right orbits. -/
def hull (S : Set (Matrix I I ℂ)) : Set (Matrix I I ℂ) :=
  {B | ∀ p, (∀ A ∈ S, Vanishes p A) → atMatrix B p = 0}

theorem subset_hull (S : Set (Matrix I I ℂ)) : S ⊆ hull S := by
  intro A h p hp
  simpa using hp A h 1 1

omit [Fintype I] [DecidableEq I] in
theorem continuous_atMatrix (p : Equation I) : Continuous fun A => atMatrix A p :=
  (continuous_eval p).comp (continuous_pi fun ij =>
    (continuous_apply ij.2).comp (continuous_apply ij.1))

theorem on_units {f : Matrix I I ℂ → ℂ} (hf : Continuous f)
    (h : ∀ U : GL I ℂ, f U.val = 0) (A : Matrix I I ℂ) : f A = 0 := by
  let g := fun z : ℂ => algebraMap ℂ (Matrix I I ℂ) z - (-A)
  have hg : Continuous g := (continuous_algebraMap ℂ _).sub continuous_const
  have he : (fun z => f (g z)) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => (0:ℂ)) := by
    apply Filter.Eventually.filter_mono (nhdsNE_le_cofinite _)
    have hu : ∀ᶠ z in cofinite, z ∉ spectrum ℂ (-A) := by
      rw [eventually_cofinite]
      simpa using (-A).finite_spectrum
    filter_upwards [hu] with z hz
    obtain ⟨U,hU⟩ := spectrum.notMem_iff.mp hz
    exact (congrArg f hU.symm).trans (h U)
  have hl := ((hf.comp hg).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have h0 := tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds
  simpa [g] using h0

theorem Vanishes.mul {p : Equation I} {A : Matrix I I ℂ} (h : Vanishes p A)
    (L R : Matrix I I ℂ) : atMatrix (L * A * R) p = 0 := by
  refine on_units (f := fun V => atMatrix (L*A*V) p)
    ((continuous_atMatrix p).comp (continuous_const.matrix_mul continuous_id')) ?_ R
  intro V
  exact on_units (f := fun U => atMatrix (U*A*V.val) p)
    ((continuous_atMatrix p).comp ((continuous_id'.matrix_mul continuous_const).matrix_mul
      continuous_const)) (fun U => h U V) L

/-- A polynomial in the universal matrix entries. -/
def minor {d : ℕ} (i j : Fin d → I) : Equation I :=
  (Matrix.of fun u v => (X (i u,j v) : Equation I)).det

omit [Fintype I] [DecidableEq I] in
theorem at_minor {d : ℕ} (i j : Fin d → I) (A : Matrix I I ℂ) :
    atMatrix A (minor i j) = (A.submatrix i j).det := by
  rw [minor, RingHom.map_det]
  congr 1
  ext a b : 1
  simp [atMatrix]

omit [Fintype I] [DecidableEq I] in
theorem minor_degree {d : ℕ} (i j : Fin d → I) : (minor i j).totalDegree ≤ d := by
  rw [minor, det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  have hc : (↑(↑(Equiv.Perm.sign σ) : ℤ) : Equation I).totalDegree = 0 := by
    rw [← map_intCast (C : ℂ →+* Equation I), totalDegree_C]
  rw [hc, zero_add]
  exact (totalDegree_finsetProd _ _).trans (by simp)

omit [DecidableEq I] in
theorem minor_zero {d : ℕ} (i j : Fin d → I) {A : Matrix I I ℂ}
    (h : A.rank < d) : atMatrix A (minor i j) = 0 := by
  rw [at_minor]
  by_contra hn
  have he := A.rank_submatrix_le_of_finite_width i j
  rw [rank_of_det_ne_zero hn, Fintype.card_fin] at he
  exact h.not_ge he

theorem minor_vanishes {d : ℕ} (i j : Fin d → I) {A : Matrix I I ℂ}
    (h : A.rank < d) : Vanishes (minor i j) A := by
  intro U V
  exact minor_zero i j (((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans_lt h)

end QGCT.GeometricComplexity.Orbit
