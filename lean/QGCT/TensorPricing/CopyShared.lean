module

public import QGCT.TensorPricing.CopyExchange
public import QGCT.TensorPricing.TriangleRank

/-!
# Initially shared labels in two-site transformations

A family of input matrices indexed by a label already present at both
sites has block diagonal form. On each block the process may depend
arbitrarily on this common label. The output is a sum, since the process
is free to forget the label. The optimal contextual rank multiplier is
the maximum of the individual process ranks.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

universe u v

variable {K S : Type*} [Field K] [Fintype S]

/-- Summing matrices amounts to erasing both copies of a shared label. -/
theorem rank_sum_le_sum_rank {U V : Type*} [Fintype U] [Fintype V] (M : S → Matrix U V K) :
    (∑ s, M s).rank ≤ ∑ s, (M s).rank := by
  classical
  let N := (blockDiagonal M).submatrix (Equiv.prodComm S U) (Equiv.prodComm S V)
  have he : (eraseLabel (eraseLabel N)ᵀ)ᵀ = ∑ s, M s := by
    ext i j
    simp [eraseLabel, N, Matrix.blockDiagonal_apply, Matrix.sum_apply]
  have hr := eraseLabel_rank_le (eraseLabel N)ᵀ
  rw [← Matrix.rank_transpose (eraseLabel _), he, Matrix.rank_transpose] at hr
  refine (hr.trans (eraseLabel_rank_le N)).trans_eq ?_
  rw [show N = _ from rfl, Matrix.rank_submatrix, Triangle.rank_blockDiagonal]

variable {A : Type u} {B : Type v} {C D X Y : Type*}
    [Fintype A] [Fintype B]

/-- Process with a common control label. Recover the label in either
output by including it explicitly in `C` or `D`. -/
def sharedOutput (T : S → Matrix (C × A) (D × B) K)
    (M : S → Matrix (A × X) (B × Y) K) : Matrix (C × X) (D × Y) K :=
  ∑ s, applyProcess (T s) (M s)

noncomputable def maxBranchRank (T : S → Matrix (C × A) (D × B) K) : ℕ :=
  univ.sup fun s => (T s).rank

variable [Fintype C] [Fintype D] [DecidableEq S]

omit [DecidableEq S] in
/-- Each branch may have a different process rank, even for correlated inputs. -/
theorem sharedOutput_rank_le_sum [Fintype X] [Fintype Y]
    (T : S → Matrix (C × A) (D × B) K) (M : S → Matrix (A × X) (B × Y) K) :
    (sharedOutput T M).rank ≤ ∑ s, (T s).rank * (M s).rank :=
  (rank_sum_le_sum_rank _).trans (sum_le_sum fun s _ => rank_applyProcess_le (T s) (M s))

theorem sharedOutput_rank_le [Fintype X] [Fintype Y]
    (T : S → Matrix (C × A) (D × B) K) (M : S → Matrix (A × X) (B × Y) K) :
    (sharedOutput T M).rank ≤ maxBranchRank T * (blockDiagonal M).rank := by
  rw [Triangle.rank_blockDiagonal, mul_sum]
  exact (sharedOutput_rank_le_sum T M).trans (sum_le_sum fun s _ =>
    Nat.mul_le_mul_right _ (le_sup (f := fun t => (T t).rank) (mem_univ s)))

/-- Concentrate both local references on a single common label. -/
def branchReference (K A B : Type*) [Field K] [DecidableEq A] [DecidableEq B] (s : S) :
    S → Matrix (A × A) (B × B) K :=
  fun t => if t = s then localReference K A B else 0

omit [Fintype A] in
@[simp] theorem rank_branchReference [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (s : S) : (blockDiagonal (branchReference K A B s)).rank = 1 := by
  rw [Triangle.rank_blockDiagonal, sum_eq_single s]
  · simp [branchReference, rank_localReference]
  · intro t _ ht
    simp [branchReference, ht]
  · simp

omit [Fintype C] [Fintype D] in
@[simp] theorem sharedOutput_branchReference [DecidableEq A] [DecidableEq B]
    (T : S → Matrix (C × A) (D × B) K) (s : S) :
    sharedOutput T (branchReference K A B s) = T s := by
  rw [sharedOutput, sum_eq_single s]
  · simp [branchReference]
  · intro t _ ht
    ext i j
    simp [branchReference, ht, applyProcess]
  · simp

variable [Nonempty A] [Nonempty B]

theorem sharedOutput_multiplier_iff (T : S → Matrix (C × A) (D × B) K) (d : ℕ) :
    (∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (M : S → Matrix (A × X) (B × Y) K),
      (sharedOutput T M).rank ≤ d * (blockDiagonal M).rank) ↔ maxBranchRank T ≤ d := by
  classical
  constructor
  · intro hm
    refine Finset.sup_le_iff.mpr fun s _ => ?_
    simpa only [sharedOutput_branchReference, rank_branchReference, Nat.mul_one]
      using hm A B (branchReference K A B s)
  · intro hd X Y _ _ M
    exact (sharedOutput_rank_le T M).trans (Nat.mul_le_mul_right _ hd)

variable {E : Type*} [PseudoMetricSpace E]

/-- Gains over all finite contexts, measured from the actual shared input. -/
def sharedGains (a b : E) (T : S → Matrix (C × A) (D × B) K) : Set ℝ :=
  {p | ∃ (X : Type u) (Y : Type v) (_ : Fintype X) (_ : Fintype Y)
      (M : S → Matrix (A × X) (B × Y) K), 0 < (blockDiagonal M).rank ∧
        p = twoSitePrice a b (sharedOutput T M) - twoSitePrice a b (blockDiagonal M)}

/-- The heaviest common-label branch attains the full contextual bound. -/
theorem shared_greatest_gain [Nonempty S] (a b : E) (T : S → Matrix (C × A) (D × B) K) :
    IsGreatest (sharedGains a b T) (dist a b * bits (maxBranchRank T)) := by
  classical
  constructor
  · obtain ⟨s, _, hs⟩ := exists_mem_eq_sup univ univ_nonempty (fun s => (T s).rank)
    refine ⟨A, B, inferInstance, inferInstance, branchReference K A B s, by simp, ?_⟩
    simp only [twoSitePrice, maxBranchRank, hs, sharedOutput_branchReference,
      rank_branchReference, bits_one, mul_zero, sub_zero]
  · rintro _ ⟨X, Y, hX, hY, M, _, rfl⟩
    exact price_sub_le_of_rank_le a b _ _ _ (sharedOutput_rank_le T M)

variable [Nonempty S] [DecidableEq C] [DecidableEq D]

/-- Shared inputs may influence both outputs without charge. A private
input can only influence its own site in a universally nonincreasing map. -/
theorem shared_deterministic_nonincrease_iff (a b : E) (hab : 0 < dist a b)
    (f : S → A → B → C) (g : S → A → B → D) :
    (∀ p ∈ sharedGains a b (fun s => deterministicProcess K (f s) (g s)), p ≤ 0) ↔
      ∀ s, LocalOutputs (f s) (g s) := by
  let T := fun s => deterministicProcess K (f s) (g s)
  have hm := shared_greatest_gain a b T
  constructor
  · intro hn s
    apply (deterministic_rank_one_iff (K := K) (f s) (g s)).mp
    have hp := deterministic_rank_pos (K := K) (f s) (g s)
    refine le_antisymm ?_ hp
    by_contra! hg
    have hs : (T s).rank ≤ maxBranchRank T :=
      le_sup (f := fun t => (T t).rank) (mem_univ s)
    exact (mul_pos hab (bits_pos (hg.trans_le hs))).not_ge (hn _ hm.1)
  · intro hl p hp
    have he : (fun s => (T s).rank) = fun _ => 1 :=
      funext fun s => (deterministic_rank_one_iff _ _).mpr (hl s)
    have hu : maxBranchRank T = 1 := by
      rw [maxBranchRank, he, Finset.sup_const univ_nonempty]
    exact (hm.2 hp).trans (by simp [hu])

variable {H J : Type*} [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]

/-- If the transmitted functions can depend on the shared data, maximize
their joint image-size product using the same common label. -/
theorem sharedExchange_greatest_gain (a b : E) (f : S → A → C) (h : S → A → H)
    (k : S → B → J) (g : S → B → D) :
    IsGreatest (sharedGains a b (fun s => exchangeProcess K (f s) (h s) (k s) (g s)))
      (dist a b * bits (univ.sup fun s =>
        Fintype.card (Set.range (h s)) * Fintype.card (Set.range (k s)))) := by
  simpa only [maxBranchRank, exchange_rank] using
    shared_greatest_gain a b (fun s => exchangeProcess K (f s) (h s) (k s) (g s))

/-- Initially shared labels can be kept at either site, transformed, or
forgotten. Only the two private labels crossing the cut contribute. -/
theorem sharedExchange_fixed_greatest_gain (a b : E) (f : S → A → C) (h : A → H)
    (k : B → J) (g : S → B → D) :
    IsGreatest (sharedGains a b (fun s => exchangeProcess K (f s) h k (g s)))
      (dist a b * (bits (Fintype.card (Set.range h)) + bits (Fintype.card (Set.range k)))) := by
  have hh : 0 < Fintype.card (Set.range h) :=
    Fintype.card_pos_iff.mpr (Set.range_nonempty h).to_subtype
  have hk : 0 < Fintype.card (Set.range k) :=
    Fintype.card_pos_iff.mpr (Set.range_nonempty k).to_subtype
  have ht := sharedExchange_greatest_gain (K := K) a b f (fun _ => h) (fun _ => k) g
  rwa [Finset.sup_const univ_nonempty, bits_mul hh hk] at ht

end QGCT.TensorPricing
