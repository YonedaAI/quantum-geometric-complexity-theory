module

public import QGCT.Batch.Separation

/-!
# Quantitative simulation by separated conflicts

If a batch has average gate cost `a`, a target of ordinary circuit cost
`C` has a family of `k` sequentially separated internal conflicts with
`C ≤ |E| + (k + 1) floor(d a)`. Here `E` is any prepaid support and
`d ≥ 1` is an arbitrary internal cost threshold. The same bound holds for
the cost of producing the target and the selected conflicts together.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n d N c w k r : ℕ} {R : Rules (Pool n)} {t x : BooleanFunction n}
  {E S T U V X Y : Pool n}

/-- Shared supports count each gate output once, including across targets. -/
theorem run_to_pool {U : Pool n} (h : ∀ x ∈ X, Derives ∅ V x) (hi : inputs n ⊆ U) :
    ∃ c, c ≤ (V \ U).ncard ∧ Run (rules n) {U} {X} c := by
  by_cases hx : X ⊆ U
  · exact ⟨0, Nat.zero_le _, discard_run hx⟩
  have hc : ¬ ClosedUnder V U := fun hu => hx (fun x he => h x he U hi (Set.empty_subset _) hu)
  unfold ClosedUnder at hc
  push Not at hc
  obtain ⟨o, v, hw, hv, hn⟩ := hc
  let W := insert (applyGate o v) U
  have hu : U ⊆ W := Set.subset_insert _ _
  have hd : (V \ W).ncard < (V \ U).ncard :=
    Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (Set.sdiff_subset_sdiff_right hu)).mpr
      ⟨applyGate o v, ⟨hw, hn⟩, fun he => he.2 (Set.mem_insert _ _)⟩)
  obtain ⟨c, hl, hr⟩ := run_to_pool h (hi.trans hu)
  exact ⟨1+c, by omega, (gate_run U o v hv).trans hr⟩
termination_by (V \ U).ncard

theorem pool_bound (h : ∀ x ∈ X, Derives ∅ V x) : poolCost X ≤ V.ncard := by
  obtain ⟨c, hc, hu⟩ := run_to_pool h (U := inputs n) Set.Subset.rfl
  have hr : Run (rules n) (1 • {∅}) (1 • {X}) c := by
    rw [one_nsmul, one_nsmul]
    simpa only [zero_add] using (seed_run n).trans hu
  rw [← batchCost_one]
  exact (batchCost_le (produces_iff.mpr hr)).trans (hc.trans (Set.ncard_le_ncard Set.sdiff_subset))

theorem pool_supported (X : Pool n) :
    ∃ V : Pool n, V.ncard ≤ poolCost X ∧ ∀ x ∈ X, Derives ∅ V x := by
  have hs : Supported ∅ ∅ ({∅} : Multiset (Pool n)) := by simp
  obtain ⟨V, hv, hu⟩ := (pool_run X).support hs
  exact ⟨V, by simpa using hv, supported_singleton.mp hu⟩

theorem Conflict.hard (h : Conflict R x d) :
    d < complexity interpretation (single x) := by
  rw [← singleton_cost_one, batchCost_one]
  obtain ⟨V, hv, hu⟩ := pool_supported {x}
  exact lt_of_not_ge fun he => h.expensive
    ⟨V, hv.trans he, (hu x rfl).context (Set.empty_subset _)⟩

theorem Chain.lower (h : Chain R t E d w X U) :
    E.ncard + X.ncard * (d + 1) ≤ U.ncard := by
  induction h with
  | nil => simp
  | @push X U V x hp hx he _ hu ih =>
    have hl : d < (V \ U).ncard :=
      lt_of_not_ge fun hm => hx.2 ⟨_, hm, hu.context (Set.empty_subset _)⟩
    have ht := Set.ncard_sdiff_add_ncard V U
    rw [Set.union_eq_self_of_subset_right he] at ht
    rw [Set.ncard_insert_of_notMem (hp.fresh hx), Nat.add_mul, Nat.one_mul]
    omega

theorem Chain.joint (h : Chain R t E d w X U) (ht : Within U ∅ t w) :
    poolCost (insert t X) ≤ E.ncard + (X.ncard + 1) * w := by
  obtain ⟨V, hv, hl, hu⟩ := ht.extend
  have he : ∀ x ∈ insert t X, Derives ∅ V x := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hu
    · exact (h.derives _ hx).mono hv
  apply (pool_bound he).trans
  have hs := h.size
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The circuit for the target can also supply every selected conflict. -/
theorem Run.separated (E : Pool n) (hd : 1 ≤ d) (hr : R ⊆ rules n) (hn : 0 < N)
    (u : Run R (N • {∅}) (N • {{t}}) c) :
    ∃ X, Separated R t E d X ∧
      poolCost (insert t X) ≤ E.ncard + (X.ncard + 1) * (d*c/N) := by
  obtain ⟨X, U, hu, ht⟩ := Chain.finish (E := E) hd hr hn u .nil
  exact ⟨X, hu.separated, hu.joint ht⟩

theorem Run.simulate (E : Pool n) (hd : 1 ≤ d) (hr : R ⊆ rules n)
    (u : Run R (N • {∅}) (N • {{t}}) c) :
    ∃ X, Separated R t E d X ∧
      N * complexity interpretation (Cslib.Circuits.single t) ≤ N * E.ncard + (X.ncard + 1) * d * c := by
  by_cases hn : 0 < N
  · obtain ⟨X, hx, hu⟩ := u.separated E hd hr hn
    have hm : poolCost {t} ≤ poolCost (insert t X) :=
      (optimalPrice n).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    refine ⟨X, hx, ?_⟩
    rw [← singleton_cost_one, batchCost_one]
    apply (Nat.mul_le_mul_left N (hm.trans hu)).trans
    rw [Nat.mul_add, Nat.mul_left_comm N (X.ncard + 1), Nat.mul_assoc (X.ncard + 1) d]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _
  · refine ⟨∅, by simp [Separated], ?_⟩
    simp [Nat.eq_zero_of_not_pos hn]

/-- An unconditional bound in terms of the number of distinct costly
internal functions, with no restriction on the exchange network. -/
theorem Run.conflict_bound (hd : 1 ≤ d) (hr : R ⊆ rules n)
    (u : Run R (N • {∅}) (N • {{t}}) c) :
    N * complexity interpretation (Cslib.Circuits.single t) ≤
      ((conflicts R t ∅ d).ncard + 1) * d * c := by
  obtain ⟨X, hx, hu⟩ := u.simulate ∅ hd hr
  rw [Set.ncard_empty, Nat.mul_zero, Nat.zero_add] at hu
  exact hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Set.ncard_le_ncard hx.subset) _)))

end QGCT.Batch
