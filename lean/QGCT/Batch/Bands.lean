module

public import QGCT.Batch.Robust

/-!
# Frequency of conflicts in a prescribed cost interval

Discount any shared support and select any retained producer rules.
For a hard target, many actual paid occurrences must add functions which
are expensive from their common producer contexts but still affordable
from the inputs alone at a larger budget. The bound counts occurrences
and holds for every discount and every retained subsystem in one trace.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n d N c w : ℕ} {R Q : Rules (Pool n)} {t x : BooleanFunction n}
  {E : Pool n} {M : Multiset (Move (Pool n))} {m : Move (Pool n)}

/-- A productive gate adding an output of residual cost in `(d,w]`,
which remains expensive even given its common producer context. -/
def InBand (Q : Rules (Pool n)) (E : Pool n) (d w : ℕ) (m : Move (Pool n)) : Prop :=
  ∃ x S, Adds Q x S ∧ m = ⟨{S}, {insert x S}, 1⟩ ∧
    ¬ Within E (common Q x) x d ∧ Within E ∅ x w

def frequency (Q : Rules (Pool n)) (E : Pool n) (d w : ℕ)
    (M : Multiset (Move (Pool n))) : ℕ :=
  M.countP (InBand Q E d w)

theorem InBand.witness (h : InBand Q E d w m) (ht : ¬ Within E ∅ t w) :
    ∃ x S, Adds Q x S ∧ m = ⟨{S}, {insert x S}, 1⟩ ∧
      x ≠ t ∧ Conflict Q x d ∧ d < complexity interpretation (single x) ∧
        complexity interpretation (single x) ≤ E.ncard + w := by
  obtain ⟨x, S, hs, he, hl, hu⟩ := h
  have hc := conflict_of_expensive (R := Q) (x := x) (d := d)
    (fun hm => hl ((Within.empty.mpr hm).mono (Set.empty_subset E)))
  obtain ⟨V, _, hv, hh⟩ := hu.extend
  refine ⟨x, S, hs, he, fun h => ht (h ▸ hu), hc, hc.hard, ?_⟩
  rw [← singleton_cost_one, batchCost_one]
  exact hh.poolCost_le.trans hv

def outside (Q : Rules (Pool n)) (E : Pool n) (d w : ℕ) : Rules (Pool n) :=
  Q.filter (fun m => ¬ InBand Q E d w m)

theorem outside_subset : outside Q E d w ⊆ Q := Finset.filter_subset _ _

theorem outside_cheap (h : Within E ∅ x w) :
    Within E (common (outside Q E d w) x) x d := by
  by_cases hc : Within E (common Q x) x d
  · exact hc.context (fun _ hy S hs => hy S ⟨hs.1, outside_subset hs.2⟩)
  refine ⟨∅, by simp, Derives.given ?_⟩
  intro S hs
  have he := (Finset.mem_filter.mp hs.2).2
  exact (he ⟨x, S, ⟨hs.1, outside_subset hs.2⟩, rfl, hc, h⟩).elim

theorem omitted_outside (Q : Rules (Pool n)) (E : Pool n) (d w : ℕ)
    (M : Multiset (Move (Pool n))) :
    omitted (outside Q E d w) M = omitted Q M + frequency Q E d w M := by
  unfold omitted frequency
  induction M using Multiset.induction_on with
  | empty => simp
  | cons m M ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, ih]
    by_cases h : InBand Q E d w m
    · obtain ⟨x, S, hs, he, _⟩ := h
      have hm : m ∈ Q := he.symm ▸ hs.2
      have hc : m.cost = 1 := he.symm ▸ rfl
      simp [outside, hm, hc, Nat.add_assoc]
    · simp [outside, h]
      omega

namespace Traced

theorem band_bound (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R) (ht : ¬ Within E ∅ t w) :
    N * (w+1) ≤ d*c + (omitted Q M + frequency Q E d w M) * (w+1-d) := by
  rw [← omitted_outside]
  let B := {x | ¬ Within E ∅ x w}
  exact u.pressure hd hr (outside_subset.trans hq) (show t ∈ B from ht)
    (fun _ hx => outside_cheap (not_not.mp hx)) (fun _ hx => hx)

/-- A hard target forces over half a paid conflict per pool within a
factor of twice the average cost of the lower threshold. -/
theorem half_band (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R) (hn : 0 < N)
    (ht : ¬ Within E ∅ t (2*d*c/N)) :
    N < 2 * (omitted Q M + frequency Q E d (2*d*c/N) M) := by
  let w := 2*d*c/N
  let K := omitted Q M + frequency Q E d w M
  have hu : N*(w+1) ≤ d*c + K * (w+1-d) := u.band_bound hd hr hq ht
  have hl : 2*d*c < (w+1)*N :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self w)
  by_contra! hk
  have hm : 2*K * (w+1-d) ≤ N*(w+1) := Nat.mul_le_mul hk (Nat.sub_le _ _)
  rw [Nat.mul_assoc] at hm
  rw [Nat.mul_assoc, Nat.mul_comm (w+1)] at hl
  omega

/-- After removing up to half a paid occurrence per pool, over a
quarter of a paid occurrence per pool is still forced in the wider band. -/
theorem quarter_band (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hd : 1 ≤ d) (hr : R ⊆ rules n) (hq : Q ⊆ R) (hn : 0 < N)
    (hq' : 2 * omitted Q M ≤ N)
    (ht : ¬ Within E ∅ t (4*d*c/N)) :
    N < 4 * frequency Q E d (4*d*c/N) M := by
  let w := 4*d*c/N
  let K := omitted Q M + frequency Q E d w M
  have hu : N*(w+1) ≤ d*c + K * (w+1-d) := u.band_bound hd hr hq ht
  have hl : 4*d*c < (w+1)*N :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self w)
  by_contra! hk
  have hk' : 4*K ≤ 3*N := by unfold K w; omega
  have hm := Nat.mul_le_mul hk' (Nat.sub_le (w+1) d)
  rw [Nat.mul_assoc, Nat.mul_assoc 3] at hm
  rw [Nat.mul_assoc, Nat.mul_comm (w+1)] at hl
  omega

end Traced

end QGCT.Batch
