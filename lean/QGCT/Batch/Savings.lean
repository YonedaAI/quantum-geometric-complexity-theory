module

public import QGCT.Batch.Characterization

/-!
# Finite witnesses for loss of a factor

The attainment and overhead theorems turn a strict gap in the limit
into a finite batch saving. For a fixed input length, one batch size
works simultaneously for every target pool and grows only linearly in
the proposed factor. The constant may depend on the input length.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {n d N c : ℕ} {T : Pool n}

/-- Some rationally normalized submodular price approximates the exact
one-pool cost to within factor `d`. The definition also covers zero cost. -/
def HasFactor (T : Pool n) (d : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, b * poolCost T ≤ d * p.value T

theorem hasFactor_iff_maximum :
    HasFactor T d ↔ (poolCost T : ℝ) ≤ d * maximumPrice T := by
  constructor
  · rintro ⟨b, hb, p, hp⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left (price_le_maximum p hb T) (Nat.cast_nonneg _))
    rw [← mul_div_assoc, le_div_iff₀ (show (0 : ℝ) < b by exact_mod_cast hb), mul_comm]
    exact_mod_cast hp
  · intro h
    obtain ⟨b, hb, p, hp⟩ := maximumPrice_attained T
    rw [← hp, ← mul_div_assoc, le_div_iff₀ (show (0 : ℝ) < b by exact_mod_cast hb), mul_comm] at h
    exact ⟨b, hb, p, by exact_mod_cast h⟩

theorem HasFactor.mono {e : ℕ} (h : HasFactor T d) (he : d ≤ e) : HasFactor T e := by
  obtain ⟨b, hb, p, hp⟩ := h
  exact ⟨b, hb, p, hp.trans (Nat.mul_le_mul_right _ he)⟩

theorem HasFactor.bound (h : HasFactor T d) (N : ℕ) :
    N * poolCost T ≤ d * batchCost T N := by
  obtain ⟨b, hb, p, hp⟩ := h
  apply Nat.le_of_mul_le_mul_left _ hb
  linarith only [Nat.mul_le_mul_left N hp, Nat.mul_le_mul_left d (price_le_batch p hb T N)]

theorem HasFactor.run_bound (h : HasFactor T d) (u : Produces T N c) :
    N * poolCost T ≤ d * c :=
  (h.bound N).trans (Nat.mul_le_mul_left _ (batchCost_le u))

/-- A single arithmetically exact bound on the discrepancy at every N. -/
theorem integral_overhead (T : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ (p : SubmodPrice n b) (L : ℕ), ∀ N,
      b * batchCost T N ≤ N * p.value T + L := by
  obtain ⟨b, hb, p, hp⟩ := maximumPrice_attained T
  obtain ⟨C, hc⟩ := bounded_overhead T
  refine ⟨b, hb, p, b*C, fun N => ?_⟩
  have ht := (hc N).2
  rw [← hp] at ht
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hu := mul_le_mul_of_nonneg_left ht hb'.le
  rw [mul_add, mul_left_comm _ (N : ℝ), mul_div_cancel₀ _ hb'.ne'] at hu
  exact_mod_cast hu

/-- Every target has a threshold linear in the requested factor, above
which every batch size detects the presence or absence of that factor. -/
theorem eventual_test (T : Pool n) : ∃ L : ℕ, ∀ d N, d * L < N →
    (HasFactor T d ↔ N * poolCost T ≤ d * batchCost T N) := by
  obtain ⟨b, hb, p, L, hu⟩ := integral_overhead T
  refine ⟨L, fun d N hN => ⟨fun h => h.bound N, ?_⟩⟩
  intro h
  refine ⟨b, hb, p, ?_⟩
  by_contra! he
  have hl : d * p.value T + 1 ≤ b * poolCost T := he
  linarith only [hN, Nat.mul_le_mul_left N hl, Nat.mul_le_mul_left b h, Nat.mul_le_mul_left d (hu N)]

/-- The threshold can be fixed before the target pool is known. -/
theorem uniform_test (n : ℕ) : ∃ L : ℕ, ∀ (T : Pool n) d N, d * L < N →
    (HasFactor T d ↔ N * poolCost T ≤ d * batchCost T N) := by
  choose u hu using fun T : Pool n => eventual_test T
  obtain ⟨S, _, hs⟩ := univ.exists_max_image u univ_nonempty
  exact ⟨u S, fun T d N hN => hu T d N
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (hs T (mem_univ _))) hN)⟩

/-- A single finite test size for all target functions of this arity. -/
theorem one_size_test (n : ℕ) : ∃ L : ℕ, ∀ (f : BooleanFunction n) d,
    HasFactor {f} d ↔ (d * L + 1) * complexity interpretation (single f) ≤
      d * batchCost {f} (d * L + 1) := by
  obtain ⟨L, h⟩ := uniform_test n
  refine ⟨L, fun f d => ?_⟩
  rw [← singleton_cost_one, batchCost_one]
  exact h {f} d _ (Nat.lt_succ_self _)

theorem hasFactor_iff_runs :
    HasFactor T d ↔ ∀ N c, Produces T N c → N * poolCost T ≤ d * c := by
  constructor
  · exact fun h _ _ u => h.run_bound u
  · intro h
    obtain ⟨L, ht⟩ := eventual_test T
    exact (ht d _ (Nat.lt_succ_self _)).mpr (h _ _ (batchCost_spec T _))

/-- A failure is witnessed by an actual finite sequential exchange,
with a strict saving measured in whole gate counts. -/
theorem no_factor_iff_saving :
    ¬ HasFactor T d ↔ ∃ N c, 0 < N ∧ Produces T N c ∧ d * c < N * poolCost T := by
  constructor
  · intro h
    obtain ⟨L, ht⟩ := eventual_test T
    exact ⟨d*L+1, _, Nat.succ_pos _, batchCost_spec T _,
      lt_of_not_ge ((ht d _ (Nat.lt_succ_self _)).not.mp h)⟩
  · rintro ⟨N, c, _, u, hu⟩ h
    exact hu.not_ge (h.run_bound u)

end QGCT.Batch
