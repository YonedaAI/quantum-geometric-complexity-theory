module

public import QGCT.BooleanSemantics.Coefficients

/-!
# Sharp freedom of formal jets in a Boolean congruence class

A jet below `D` specifies the homogeneous components numbered `0, …, D - 1`.
A homogeneous correction in degree `D` suffices to match the entire Boolean table
exactly when the table has multilinear degree at most `D` and the constants agree.
The correction uses only variables already occurring in each monomial.
No division, field-size assumption or bound on the number of variables is needed.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Finset MvPolynomial
open Cslib.BitString (bitPoint bitVal boolIdeal mem_boolIdeal_iff_forall_eval_bitPoint)

variable {ι R : Type*} [CommRing R]

@[simp] theorem coeff_zero_multilinearize (p : MvPolynomial ι R) :
    (multilinearize p).coeff 0 = p.coeff 0 := by
  have hz : (bitPoint (fun _ : ι => false) : ι → R) = 0 := by
    funext i
    simp [bitPoint]
  simpa only [hz, eval_zero, constantCoeff_eq] using
    eval_multilinearize p (fun _ => false)

theorem coeff_zero_eq_of_sub_mem_boolIdeal {p q : MvPolynomial ι R}
    (h : p - q ∈ boolIdeal ι R) : p.coeff 0 = q.coeff 0 := by
  rw [← coeff_zero_multilinearize p, sub_mem_boolIdeal_iff.mp h, coeff_zero_multilinearize]

/-- A nonconstant monomial can be raised to any higher degree without changing its support. -/
theorem exists_exp_same_support {m : ι →₀ ℕ} (hm : m ≠ 0) {D : ℕ} (hd : m.degree ≤ D) :
    ∃ t : ι →₀ ℕ, t.degree = D ∧ t.support = m.support := by
  classical
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp (mt Finsupp.support_eq_empty.mp hm)
  refine ⟨m + Finsupp.single i (D - m.degree), ?_, ?_⟩
  · rw [map_add, Finsupp.degree_single, Nat.add_sub_of_le hd]
  · rw [Finsupp.support_add_eq_union, union_eq_left]
    exact Finsupp.support_single_subset.trans (singleton_subset_iff.mpr hi)

/-- Raise every term of a polynomial with zero constant term to a common degree
without changing its values on the cube. -/
theorem exists_homogeneous_lift {p : MvPolynomial ι R} (h0 : p.coeff 0 = 0)
    {D : ℕ} (hd : p.totalDegree ≤ D) :
    ∃ q : MvPolynomial ι R, q.IsHomogeneous D ∧ q - p ∈ boolIdeal ι R := by
  classical
  have h (m : ι →₀ ℕ) (hm : m ∈ p.support) :
      ∃ t : ι →₀ ℕ, t.degree = D ∧ t.support = m.support := by
    have hne : m ≠ 0 := fun heq => (notMem_support_iff.mpr h0) (heq ▸ hm)
    exact exists_exp_same_support hne ((le_totalDegree hm).trans hd)
  let t (m : ι →₀ ℕ) : ι →₀ ℕ := if hm : m ∈ p.support then (h m hm).choose else 0
  have ht (m) (hm : m ∈ p.support) : (t m).degree = D ∧ (t m).support = m.support := by
    simpa only [t, dite_eq_left hm] using (h m hm).choose_spec
  refine ⟨∑ m ∈ p.support, monomial (t m) (p.coeff m), ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ (ht m hm).1
  · rw [mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    rw [map_sub, sub_eq_zero]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    exact sum_congr rfl fun m hm => by
      rw [eval_bitPoint_monomial, eval_bitPoint_monomial, (ht m hm).2]

/-- Classification of Boolean functions admitting a positive-degree homogeneous
representative over the original variables. -/
theorem exists_homogeneous_lift_iff (p : MvPolynomial ι R) {D : ℕ} (hD : 0 < D) :
    (∃ q : MvPolynomial ι R, q.IsHomogeneous D ∧ q - p ∈ boolIdeal ι R) ↔
      p.coeff 0 = 0 ∧ (multilinearize p).totalDegree ≤ D := by
  constructor
  · rintro ⟨q, hq, h⟩
    rw [← coeff_zero_eq_of_sub_mem_boolIdeal h, ← sub_mem_boolIdeal_iff.mp h]
    exact ⟨hq.coeff_eq_zero (by simpa using hD.ne),
      (totalDegree_multilinearize_le q).trans hq.totalDegree_le⟩
  · rintro ⟨h0, hd⟩
    obtain ⟨q, hq, h⟩ := exists_homogeneous_lift ((coeff_zero_multilinearize p).trans h0) hd
    rw [sub_mem_boolIdeal_iff, multilinearize_eq_self (multilinearize_mem p)] at h
    exact ⟨q, hq, sub_mem_boolIdeal_iff.mpr h⟩

/-- The prescribed terms below the correction degree. -/
def jet (D : ℕ) (A : ℕ → MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ n ∈ range D, A n

theorem component_jet {D : ℕ} {A : ℕ → MvPolynomial ι R}
    (hA : ∀ n < D, (A n).IsHomogeneous n) {n : ℕ} (hn : n < D) :
    homogeneousComponent n (jet D A) = A n := by
  rw [jet, map_sum, sum_eq_single_of_mem n (mem_range.mpr hn),
    homogeneousComponent_eq_self (hA n hn)]
  intro k hk hkn
  rw [homogeneousComponent_of_mem (hA k (mem_range.mp hk)), ite_eq_right hkn.symm]

theorem totalDegree_jet_lt {D : ℕ} (hD : 0 < D) {A : ℕ → MvPolynomial ι R}
    (hA : ∀ n < D, (A n).IsHomogeneous n) : (jet D A).totalDegree < D := by
  have h : (jet D A).totalDegree ≤ D - 1 := by
    refine totalDegree_finsetSum_le fun n hn => ?_
    have hlt := mem_range.mp hn
    exact (hA n hlt).totalDegree_le.trans (by omega)
  omega

/-- **Sharp jet realization.** The only conditions for matching a truth table
with freely prescribed components below positive degree `D` and total degree at
most `D` are the semantic degree bound, the constant term, and homogeneity. -/
theorem exists_rep_with_jet_iff (p : MvPolynomial ι R) {D : ℕ} (hD : 0 < D)
    (A : ℕ → MvPolynomial ι R) :
    (∃ q : MvPolynomial ι R, q - p ∈ boolIdeal ι R ∧ q.totalDegree ≤ D ∧
      ∀ n < D, homogeneousComponent n q = A n) ↔
    (multilinearize p).totalDegree ≤ D ∧ A 0 = C (p.coeff 0) ∧
      ∀ n < D, (A n).IsHomogeneous n := by
  constructor
  · rintro ⟨q, h, hd, hj⟩
    refine ⟨?_, ?_, fun n hn => ?_⟩
    · rw [← sub_mem_boolIdeal_iff.mp h]
      exact (totalDegree_multilinearize_le q).trans hd
    · rw [← hj 0 hD, homogeneousComponent_zero, coeff_zero_eq_of_sub_mem_boolIdeal h]
    · rw [← hj n hn]
      exact homogeneousComponent_isHomogeneous _ _
  · rintro ⟨hd, h0, hA⟩
    have hj0 := component_jet hA hD
    rw [homogeneousComponent_zero, h0] at hj0
    have hzero : (multilinearize p - jet D A).coeff 0 = 0 := by
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_zero_multilinearize, C_injective ι R hj0, sub_self]
    have hjd := (totalDegree_jet_lt hD hA).le
    obtain ⟨r, hr, h⟩ := exists_homogeneous_lift hzero
      ((totalDegree_sub _ _).trans (max_le hd hjd))
    refine ⟨jet D A + r, ?_, (totalDegree_add _ _).trans (max_le hjd hr.totalDegree_le), ?_⟩
    · rw [mem_boolIdeal_iff_forall_eval_bitPoint] at h ⊢
      intro x
      have he := h x
      rw [map_sub, sub_eq_zero, map_sub, eval_multilinearize] at he
      rw [map_sub, map_add, he, add_sub_cancel, sub_self]
    · intro n hn
      rw [map_add, component_jet hA hn, homogeneousComponent_of_mem hr, ite_eq_right hn.ne,
        add_zero]


/-- With no room for a correction, the prescribed jet itself must represent the table. -/
theorem exists_rep_below_iff (p : MvPolynomial ι R) {D : ℕ} (hD : 0 < D)
    {A : ℕ → MvPolynomial ι R} (hA : ∀ n < D, (A n).IsHomogeneous n) :
    (∃ q : MvPolynomial ι R, q - p ∈ boolIdeal ι R ∧ q.totalDegree < D ∧
      ∀ n < D, homogeneousComponent n q = A n) ↔ jet D A - p ∈ boolIdeal ι R := by
  constructor
  · rintro ⟨q, h, hd, hj⟩
    have heq : q = jet D A := by
      calc
        q = ∑ n ∈ range (q.totalDegree + 1), homogeneousComponent n q :=
          (sum_homogeneousComponent q).symm
        _ = ∑ n ∈ range D, homogeneousComponent n q := by
          refine sum_subset (range_mono hd) fun n _ hn => ?_
          exact homogeneousComponent_eq_zero _ _ (by simp at hn; omega)
        _ = jet D A := sum_congr rfl fun n hn => hj n (mem_range.mp hn)
    rwa [← heq]
  · exact fun h => ⟨jet D A, h, totalDegree_jet_lt hD hA, fun _ hn => component_jet hA hn⟩

/-- Every positive finite jet occurs in the Boolean ideal with one additional degree. -/
theorem exists_jet_in_boolIdeal_iff {D : ℕ} (hD : 0 < D) (A : ℕ → MvPolynomial ι R) :
    (∃ q ∈ boolIdeal ι R, q.totalDegree ≤ D ∧ ∀ n < D, homogeneousComponent n q = A n) ↔
    A 0 = 0 ∧ ∀ n < D, (A n).IsHomogeneous n := by
  have hz : multilinearize (0 : MvPolynomial ι R) = 0 :=
    multilinearize_eq_self (Submodule.zero_mem _)
  simpa [hz] using exists_rep_with_jet_iff 0 hD A

/-- The additional degree is necessary precisely when the prescribed sum is
nonzero on the Boolean cube. -/
theorem jet_needs_correction_iff {D : ℕ} (hD : 0 < D) {A : ℕ → MvPolynomial ι R}
    (hA : ∀ n < D, (A n).IsHomogeneous n) :
    (∀ q ∈ boolIdeal ι R, (∀ n < D, homogeneousComponent n q = A n) → D ≤ q.totalDegree) ↔
      jet D A ∉ boolIdeal ι R := by
  have hiff := exists_rep_below_iff (0 : MvPolynomial ι R) hD hA
  simp only [sub_zero] at hiff
  constructor
  · intro h hmem
    obtain ⟨q, hq, hlt, hj⟩ := hiff.mpr hmem
    exact (h q hq hj).not_gt hlt
  · intro h q hq hj
    exact le_of_not_gt fun hlt => h (hiff.mp ⟨q, hq, hlt, hj⟩)

/-- A single prescribed homogeneous polynomial occurs as the entire degree-`d`
component of an element of the Boolean ideal. Only one other layer is needed. -/
theorem exists_component_in_boolIdeal {d : ℕ} (hd : 0 < d)
    {a : MvPolynomial ι R} (ha : a.IsHomogeneous d) :
    ∃ q ∈ boolIdeal ι R, q.totalDegree ≤ d + 1 ∧ homogeneousComponent d q = a ∧
      ∀ n, n ≠ d → n ≠ d + 1 → homogeneousComponent n q = 0 := by
  obtain ⟨r, hr, h⟩ := exists_homogeneous_lift (ha.coeff_eq_zero (d := 0) (by simpa using hd.ne))
    (ha.totalDegree_le.trans (Nat.le_succ d))
  refine ⟨a - r, ?_, (totalDegree_sub _ _).trans
    (max_le (ha.totalDegree_le.trans (Nat.le_succ d)) hr.totalDegree_le), ?_, ?_⟩
  · simpa only [neg_sub] using (boolIdeal ι R).neg_mem h
  · rw [map_sub, homogeneousComponent_eq_self ha, homogeneousComponent_of_mem hr,
      ite_eq_right ((Nat.lt_succ_self d).ne), sub_zero]
  · intro n hnd hn
    rw [map_sub, homogeneousComponent_of_mem ha, homogeneousComponent_of_mem hr,
      ite_eq_right hnd, ite_eq_right hn, sub_zero]

/-- No nonlinear statistic of a bounded formal jet can descend to the Boolean
quotient unless it depends only on the constant term. -/
theorem invariant_of_jet_factors_through_constant {β : Type*}
    (F : MvPolynomial ι R → β) (d : ℕ)
    (hjet : ∀ p q, (∀ n ≤ d, homogeneousComponent n p = homogeneousComponent n q) → F p = F q)
    (hinv : ∀ p q, p - q ∈ boolIdeal ι R → F p = F q) (p : MvPolynomial ι R) :
    F p = F (C (p.coeff 0)) := by
  let A (n : ℕ) := homogeneousComponent n p
  have hc : (multilinearize (C (p.coeff 0) : MvPolynomial ι R)).totalDegree ≤ d + 1 :=
    (totalDegree_multilinearize_le _).trans (by simp)
  obtain ⟨q, hq, _, hj⟩ := (exists_rep_with_jet_iff (C (p.coeff 0)) (Nat.succ_pos d) A).mpr
    ⟨hc, by simp [A], fun _ _ => homogeneousComponent_isHomogeneous _ _⟩
  exact (hjet p q fun n hn => (hj n (Nat.lt_succ_of_le hn)).symm).trans (hinv _ _ hq)

end QGCT.BooleanSemantics
