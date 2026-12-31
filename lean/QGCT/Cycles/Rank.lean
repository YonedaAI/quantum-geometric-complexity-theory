module

public import QGCT.GeometricComplexity.CopyStabilizer
public import QGCT.Langlands.CycleCharacter
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank of a permutation correction in arbitrary characteristic

The kernel of the permutation minus identity consists of the functions constant
on each orbit, including singleton orbits. Summing reciprocals of periods
counts those orbits, and clearing a common denominator gives a natural-number
identity with no assumption on the characteristic.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles


variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem invariant_iff (σ : Equiv.Perm I) (x : I → K) :
    x ∈ (basisMap K σ - 1).mulVecLin.ker ↔ ∀ i, x (σ i)=x i := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,
    sub_eq_zero,funext_iff]
  have he (i) : (basisMap K σ *ᵥ x) (σ i) = x i := by
    simp [Matrix.mulVec,dotProduct,ite_mul]
  constructor
  · exact fun h i => (h (σ i)).symm.trans (he i)
  intro h i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [he,h]

omit [DecidableEq I] [Field K] in
theorem equal_on_orbit (σ : Equiv.Perm I) {x : I → K} (hx : ∀ i, x (σ i)=x i)
    {i j : I} (h : σ.SameCycle i j) : x i=x j := by
  obtain ⟨t,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ',Equiv.Perm.mul_apply,hx,ih]

/-- Each orbit freely contributes one value to an invariant vector. -/
def orbitKernel (σ : Equiv.Perm I) (K : Type*) [Field K] :
    (Langlands.Cycles σ → K) ≃ₗ[K] (basisMap K σ - 1).mulVecLin.ker where
  toFun f := ⟨fun i => f (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i), (invariant_iff σ _).mpr fun i =>
    congrArg f (Quotient.sound
      (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i)))⟩
  invFun x q := x.val q.out
  left_inv f := by
    funext q
    exact congrArg f q.out_eq
  right_inv x := by
    apply Subtype.ext
    funext i
    exact equal_on_orbit σ ((invariant_iff σ _).mp x.property)
      (Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_add_orbits (σ : Equiv.Perm I) :
    (basisMap K σ - 1).rank + Fintype.card (Langlands.Cycles σ) = Fintype.card I := by
  have hr := (basisMap K σ - 1).mulVecLin.finrank_range_add_finrank_ker
  rwa [Matrix.finrank_range_mulVecLin,← (orbitKernel σ K).finrank_eq,
    Module.finrank_pi,Module.finrank_pi] at hr

omit [Fintype I] [DecidableEq I] in
theorem period_eq (σ : Equiv.Perm I) (m : I → ℕ)
    (hp : ∀ i, ∀ t : ℕ, (σ^t) i=i ↔ m i ∣ t) (i : I) :
    m i = Function.minimalPeriod σ i := by
  have he (t : ℕ) : m i ∣ t ↔ Function.minimalPeriod σ i ∣ t := by
    rw [← hp i t,← Function.isPeriodicPt_iff_minimalPeriod_dvd,Equiv.Perm.coe_pow]
    rfl
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

omit [DecidableEq I] in
theorem orbit_count (σ : Equiv.Perm I) (m : I → ℕ) {d : ℕ}
    (hm : ∀ i, m i ∣ d) (hp : ∀ i, ∀ t : ℕ, (σ^t) i=i ↔ m i ∣ t) :
    ∑ i, d / m i = d * Fintype.card (Langlands.Cycles σ) := by
  have hs (q : Langlands.Cycles σ) (i : Fin (Langlands.cycleLength q)) :
      m (Langlands.slot q i) = m q.out := by
    rw [period_eq σ m hp,period_eq σ m hp]
    exact Function.minimalPeriod_apply_iterate
      (Function.minimalPeriod_pos_iff_mem_periodicPts.mp (Langlands.cycleLength_pos q)) i.val
  rw [← (Langlands.cycleSlots σ).sum_comp,Fintype.sum_sigma,mul_comm,
    ← card_univ,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro q _
  change ∑ i, d / m (Langlands.slot q i) = _
  simp only [hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [show Langlands.cycleLength q = m q.out from (period_eq σ m hp q.out).symm]
  exact Nat.mul_div_cancel' (hm _)

/-- Clear any common denominator of the orbit weights. -/
theorem orbit_rank_general (σ : Equiv.Perm I) (m : I → ℕ) {d : ℕ}
    (hm : ∀ i, 0 < m i ∧ m i ∣ d) (hp : ∀ i, ∀ t : ℕ, (σ^t) i=i ↔ m i ∣ t) :
    d * (basisMap K σ - 1).rank = ∑ i, (d - d/(m i)) := by
  apply Nat.add_right_cancel (m:=d*Fintype.card (Langlands.Cycles σ))
  rw [← Nat.left_distrib,rank_add_orbits,← orbit_count σ m (fun i => (hm i).2) hp,
    ← sum_add_distrib]
  simp only [Nat.sub_add_cancel (Nat.div_le_self _ _),sum_const,card_univ,
    smul_eq_mul,mul_comm]

/-- The weights for periods one, two and four are zero, two and three. -/
theorem orbit_rank (σ : Equiv.Perm I) (m : I → ℕ)
    (hm : ∀ i, 0 < m i ∧ m i ∣ 4) (hp : ∀ i, ∀ t : ℕ, (σ^t) i=i ↔ m i ∣ t) :
    4 * (basisMap K σ - 1).rank = ∑ i, (4 - 4/(m i)) :=
  orbit_rank_general σ m hm hp


end QGCT.Cycles
