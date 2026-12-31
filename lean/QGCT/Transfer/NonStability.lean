module

public import QGCT.Transfer.Lines
public import QGCT.Transfer.Packing

/-!
# Small defect without a nearby exact representation

A unital family in dimension 16 k² n assigns a nonzero test to each
of 2^n coatoms, but the intersections of distinct coatoms have zero test.
Its multiplicative defect is at most 1/k. Exact realization of just this
zero pattern costs at least 2^n dimensions over any field, even without
self-adjointness. In the small space the uniform distance to any exact
lift is at least one.
-/

@[expose] public section
noncomputable section

open Module Finset

namespace QGCT

section Exact

variable {X K V : Type*} [Fintype X] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

/-- A zero-pattern obstruction over an arbitrary field. -/
theorem exact_dimension (L : MeetLift X K V) (h : ∀ i : X, L.obs (except i) ≠ 0)
    (zero : ∀ i j : X, i ≠ j → L.obs (except i ∩ except j) = 0) :
    Fintype.card X ≤ finrank K V := by
  have aux (i : X) : ∃ x, L.obs (except i) x ≠ 0 := by
    by_contra! hn
    exact h i (LinearMap.ext hn)
  choose x hx using aux
  let v : X → V := fun i => L.obs (except i) (x i)
  have hi : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have he := congrArg (L.obs (except i)) hc
    rw [map_zero, map_sum, sum_eq_single i] at he
    · rw [map_smul, show L.obs (except i) (v i) = v i from
        DFunLike.congr_fun (L.idempotent _) (x i)] at he
      exact (smul_eq_zero.mp he).resolve_right (hx i)
    · intro j _ hj
      have hz : L.obs (except i) * L.obs (except j) = 0 :=
        (L.meet _ _).symm.trans (zero i j hj.symm)
      rw [map_smul, show L.obs (except i) (v j) = 0 from DFunLike.congr_fun hz (x j),
        smul_zero]
    · simp
  exact hi.fintype_card_le_finrank

end Exact

namespace Packing

variable {X : Type*} {q d : ℕ}

abbrev Space (d q : ℕ) := EuclideanSpace ℂ (Fin d × Fin q)

/-- In each coordinate block the word selects one basis vector. -/
def state (a : Fin d → X → Fin q) (i : X) : Space d q :=
  WithLp.toLp 2 fun p => if p.2 = a p.1 i then ((Real.sqrt d : ℂ)⁻¹) else 0

lemma inner_state (a : Fin d → X → Fin q) (i j : X) :
    inner ℂ (state a i) (state a j) = (((agreeCount a i j : ℝ) / d : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have term (t : Fin d) :
      ∑ b : Fin q, inner ℂ (state a i (t,b)) (state a j (t,b)) =
        if a t i = a t j then (d : ℂ)⁻¹ else 0 := by
    rw [sum_eq_single (a t i)]
    · by_cases e : a t i = a t j
      · simp only [state, WithLp.ofLp_toLp, e, ite_true, RCLike.inner_apply]
        simp [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt]
      · simp [state, e]
    · intro b _ hb
      simp [state, hb]
    · simp
  simp_rw [term]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp [agreeCount, div_eq_mul_inv]

lemma unit_state (a : Fin d → X → Fin q) (hd : 0 < d) (i : X) : ‖state a i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_state]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simp [agreeCount, hd']

lemma overlap_state (a : Fin d → X → Fin q) {k : ℕ} (hk : 0 < k) (hd : 0 < d)
    (i j : X) (h : agreeCount a i j * k ≤ d) :
    ‖inner ℂ (state a i) (state a j)‖ ≤ 1 / (k : ℝ) := by
  rw [inner_state, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem exists_family [Fintype X] [DecidableEq X] {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hX : Fintype.card X ≤ 2 ^ n) :
    ∃ F : LineFamily X ℂ (Space (4*k*n) (4*k)) (1 / (k : ℝ)), F.top = 1 := by
  have hd : 0 < 4*k*n := by positivity
  obtain ⟨a, ha⟩ := exists_array hX (by positivity : 0 < 4*k)
  refine ⟨⟨1, ⟨?_, ?_⟩, state a, unit_state a hd, by positivity, ?_, ?_⟩, rfl⟩
  · change (1 : Module.End ℂ (Space (4*k*n) (4*k))) * 1 = 1
    simp
  · intro x y; rfl
  · intro i
    simp
  · intro i j hij
    apply overlap_state a hk hd
    exact (Nat.mul_le_mul_right k (ha i j hij)).trans_eq (by ring)

end Packing

open Packing

variable {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {δ : ℝ}

/-- Distance strictly below one would preserve every nonzero coatom
and every zero intersection, by idempotence alone. -/
theorem LineFamily.dimension_of_nearby (F : LineFamily X ℂ H δ) (L : MeetLift X ℂ H)
    (near : ∀ A (x : H), x ≠ 0 → ‖F.obs A x - L.obs A x‖ < ‖x‖) :
    Fintype.card X ≤ finrank ℂ H := by
  apply exact_dimension L
  · intro i e
    have hn : F.vec i ≠ 0 := by intro hz; simpa [hz] using F.unit i
    have h := near (except i) _ hn
    rw [F.coatom, line_self (F.unit i), e, LinearMap.zero_apply, sub_zero] at h
    exact h.false
  · intro i j h
    let A := except i ∩ except j
    have hz : F.obs A = 0 := F.intersection (except_ne_univ _) (except_ne_univ _)
      (fun he => h (except_injective he))
    apply LinearMap.ext
    intro x
    change L.obs A x = 0
    by_contra hn
    have he := near A _ hn
    rw [hz, LinearMap.zero_apply, zero_sub, norm_neg, show L.obs A (L.obs A x) = L.obs A x
      from DFunLike.congr_fun (L.idempotent A) x] at he
    exact he.false

/-- Arbitrarily small uniform defect coexists with maximum distance from
the exact lifts. The example is unital and complex. -/
theorem far_from_exact {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (small : 16*k^2*n < 2^n) :
    ∃ M : ProjectiveLift (Fin (2^n)) ℂ (Space (4*k*n) (4*k)) (1 / (k : ℝ)),
      M.obs Set.univ = 1 ∧ (∀ i, M.rank (except i) = 1) ∧
      ∀ L : MeetLift (Fin (2^n)) ℂ (Space (4*k*n) (4*k)),
        ∃ A x, x ≠ 0 ∧ ‖x‖ ≤ ‖M.obs A x - L.obs A x‖ := by
  obtain ⟨F, he⟩ := exists_family (X := Fin (2^n)) hk hn (by simp)
  refine ⟨F.toLift, F.full.trans he, fun i => ?_, fun L => ?_⟩
  · change finrank ℂ (LinearMap.range (F.obs (except i))) = 1
    rw [F.coatom]
    exact line_rank (F.unit i)
  · by_contra! hf
    have h := F.dimension_of_nearby L hf
    rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h
    exact small.not_ge (h.trans_eq (by ring))

end QGCT
