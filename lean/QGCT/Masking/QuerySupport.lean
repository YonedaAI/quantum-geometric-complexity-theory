module

public import QGCT.Masking.QueryFaces
public import QGCT.Masking.QueryLeakage

/-!
# Support and approximate support of a quantum acceptance probability

If one value exceeds a given threshold by a sufficiently large factor,
at least a 2⁻ᵗ fraction of the entire truth-table cube exceeds that
threshold. There is no uniform acceptance assumption on those tables.
The zero-threshold case recovers the support bound with no loss.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n t k : ℕ} {p : BooleanFunction n → ℂ}
  {C : Finset (BooleanFunction n)} {ε : ℝ}

theorem outside_exists (hc : 2^t * #C < 2^(2^n)) : ∃ g, g ∉ C := by
  by_contra! h
  have hu : #C < 2^(2^n) := (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt hc
  have he : C = univ := eq_univ_of_forall h
  simp [he,BooleanFunction,BitString] at hu

/-- A set of this size misses a face in every orientation. -/
theorem Expansion.global_bound (hp : Expansion t p) (hc : 2^t * #C < 2^(2^n))
    (hε : 0 ≤ ε) (h : ∀ f ∉ C, |(p f).re| ≤ ε) (g : BooleanFunction n) :
    |(p g).re| ≤ (2 * 2^n + 1 : ℝ)^t * ε := by
  exact hp.face_bound (Faces.small hc) hε h g

namespace Experiment

variable (E : Experiment n t)

theorem global_bound (hc : 2^t * #C < 2^(2^n))
    (hε : 0 ≤ ε) (h : ∀ f ∉ C, E.accept f ≤ ε) (g : BooleanFunction n) :
    E.accept g ≤ (2 * 2^n + 1 : ℝ)^(2*t) * ε := by
  exact E.face_bound (Faces.small hc) hε h g

/-- Every positive value forces exponentially many positive values.
Replacing positivity by a threshold costs an explicit factor. -/
theorem large_support (hε : 0 ≤ ε) {g : BooleanFunction n}
    (hg : (2 * 2^n + 1 : ℝ)^(2*t) * ε < E.accept g) :
    2^(2^n) ≤ 2^t * #{f | ε < E.accept f} := by
  by_contra! hc
  apply hg.not_ge
  exact E.global_bound hc hε (by simp) g

theorem one_sided (hc : #C ≤ 2^k) (hz : ∀ f ∉ C, E.accept f = 0)
    {g : BooleanFunction n} (hg : 0 < E.accept g) : 2^n ≤ t + k := by
  by_contra! h
  have he : 2^t * #C < 2^(2^n) := by
    apply (Nat.mul_le_mul_left (2^t) hc).trans_lt
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) h
  have hh := E.global_bound he le_rfl (fun f hf => (hz f hf).le) g
  exact hg.not_ge (by simpa using hh)

end Experiment
end Coherent

end QGCT.Masking
