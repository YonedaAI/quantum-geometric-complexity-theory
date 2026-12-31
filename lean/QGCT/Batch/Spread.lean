module

public import QGCT.Batch.Bands

/-!
# Simultaneous necessary conditions for a large distortion

One actual irreducible execution witnesses all the conclusions at once.
Every retained subsystem obtained by deleting at most half a paid
occurrence per pool still has a large separated family and a positive
frequency of conflicts in the specified interval. Both conclusions hold
with any small prepaid support chosen after the deletion.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n a k N c : ℕ} {R Q : Rules (Pool n)} {t : BooleanFunction n}
  {M : Multiset (Move (Pool n))}

/-- Every successful saving trace in a core actually uses every rule. -/
theorem Core.trace_exact (h : Core R t a)
    (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hs : a*c < N * complexity interpretation (single t)) :
    M.toFinset = R := by
  have hl : M.toFinset ⊆ R := fun m hm => u.allowed m (Multiset.mem_toFinset.mp hm)
  apply Finset.Subset.antisymm hl
  by_contra hn
  exact h.minimal M.toFinset ⟨hl, hn⟩ ⟨N, c,
    (u.restrict fun _ hm => Multiset.mem_toFinset.mpr hm).run, hs⟩

/-- The threshold and upper end of the interval use only the desired
scale `k` and the average number of gates per pool. -/
def Spread (R : Rules (Pool n)) (t : BooleanFunction n)
    (N c k : ℕ) (M : Multiset (Move (Pool n))) : Prop :=
  ∀ Q ⊆ R, 2 * omitted Q M ≤ N → ∀ E : Pool n, E.ncard ≤ k →
    (∃ X, Separated Q t E k X ∧ k < X.ncard) ∧
      ¬ Within E ∅ t (4*k*c/N) ∧ N < 4 * frequency Q E k (4*k*c/N) M

theorem Traced.spread (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hr : R ⊆ rules n) (hk : 1 ≤ k)
    (hs : 8*k^2*c < N * complexity interpretation (single t)) :
    Spread R t N c k M := by
  have hn : 0 < N := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.zero_mul] at hs
    omega
  have ht : 0 < complexity interpretation (single t) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hs
    omega
  have hc := cost_ge_pools hr u.run ht
  have hk' : k ≤ k^2 := by simpa [pow_two] using Nat.le_mul_of_pos_left k hk
  intro Q hq hm E he
  have hu : ¬ Within E ∅ t (4*k*c/N) := by
    intro hu
    obtain ⟨V, _, hv, hh⟩ := hu.extend
    rw [← singleton_cost_one, batchCost_one] at hs
    apply hs.not_ge
    apply (Nat.mul_le_mul_left N (hh.poolCost_le.trans hv)).trans
    rw [Nat.mul_add]
    have hl : N * E.ncard ≤ k*c := by
      rw [Nat.mul_comm k]
      exact Nat.mul_le_mul hc he
    have hh := Nat.add_le_add hl (Nat.mul_div_le (4*k*c) N)
    apply hh.trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have ha : 2 * (k + (k + 1) * k) ≤ 8*k^2 := by
    rw [Nat.add_mul, Nat.one_mul, ← pow_two]
    omega
  exact ⟨u.many hk hr hq hm (lt_of_le_of_lt (Nat.mul_le_mul_right c ha) hs) he,
    hu, u.quarter_band hk hr hq hn hm hu⟩

theorem Core.spread (h : Core R t (8*k^2)) (hk : 1 ≤ k) :
    ∃ N c M, Traced R (N • {∅}) (N • {{t}}) c M ∧ M.toFinset = R ∧
      8*k^2*c < N * complexity interpretation (single t) ∧ Spread R t N c k M := by
  obtain ⟨N, c, u, hs⟩ := h.saving
  obtain ⟨M, hu⟩ := u.trace
  exact ⟨N, c, M, hu, h.trace_exact hu hs, hs, hu.spread h.allowed hk hs⟩

/-- Arbitrarily large polynomial scales are necessary in the very same
execution as the saving. The converse retains the explicit saving
hypothesis, as high frequencies alone need not generate the target. -/
theorem not_polynomial_iff_spread :
    ¬ PolynomialDistortion ↔ ∀ e m : ℕ, ∃ n ≥ m, ∃ (t : BooleanFunction n)
      (R : Rules (Pool n)) (N c : ℕ) (M : Multiset (Move (Pool n))),
        Core R t (8*(n^e)^2) ∧ Traced R (N • {∅}) (N • {{t}}) c M ∧ M.toFinset = R ∧
          8*(n^e)^2*c < N * complexity interpretation (single t) ∧ Spread R t N c (n^e) M := by
  rw [polynomial_iff_eventual]
  push Not
  constructor
  · intro h e m
    obtain ⟨n, hn, t, ht⟩ := h (e*2+1) (max m 8)
    have ha : 8*(n^e)^2 ≤ n^(e*2+1) := by
      rw [← pow_mul, pow_succ, Nat.mul_comm 8]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨R, hr⟩ := no_factor_iff_core.mp (show ¬ HasFactor {t} (8*(n^e)^2) from
      fun hu => ht (hu.mono ha))
    obtain ⟨N, c, M, hu, he, hs, hf⟩ := hr.spread (Nat.pow_pos (by omega))
    exact ⟨n, by omega, t, R, N, c, M, hr, hu, he, hs, hf⟩
  · intro h e m
    obtain ⟨n, hn, t, R, _, _, _, hr, _⟩ := h e (max m 1)
    have hp : 0 < n^e := Nat.pow_pos (by omega)
    have hl : n^e ≤ 8*(n^e)^2 := by
      rw [pow_two]
      exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_left _ (by decide))
    exact ⟨n, by omega, t, fun hu => no_factor_iff_core.mpr ⟨R, hr⟩ (hu.mono hl)⟩

end QGCT.Batch
