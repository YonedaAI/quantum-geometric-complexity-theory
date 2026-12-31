module

public import QGCT.Batch.Consensus

/-!
# Per-function disagreement in a saving execution

The discount can change as the simulation proceeds. At each stage choose
a common recipe independently for each function whenever it succeeds on
all but a fraction `N/(2c)` of its own producer occurrences. The retained
trace still has enough weight to afford one exceptional function. Thus
the separation conclusion can require failure of every such recipe for
each selected function, even after all earlier selections are supplied.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n d N c k w : ℕ} {R : Rules (Pool n)} {t x : BooleanFunction n}
  {E X U Y : Pool n} {M : Multiset (Move (Pool n))}

/-- A fixed extra operand set succeeds in enough producer occurrences. -/
def Consensus (M : Multiset (Move (Pool n))) (N c : ℕ) (E X : Pool n)
    (x : BooleanFunction n) (d : ℕ) : Prop :=
  ∃ S, Within E (X ∪ S) x d ∧ 2*c * failures M x S ≤ N * productions M x

theorem Consensus.substitute (h : Consensus M N c E Y x d) (he : E ⊆ U)
    (hy : ∀ y ∈ Y, Derives ∅ U y) : Consensus M N c U ∅ x d := by
  obtain ⟨S, hs, hu⟩ := h
  exact ⟨S, by rw [Set.empty_union]; exact hs.substitute he hy, hu⟩

/-- Separate recipes are selected for different functions. No relation
between the number of occurrences of distinct functions is assumed. -/
theorem Traced.recipes (u : Traced R (N • {∅}) (N • {{t}}) c M) (E : Pool n) (d : ℕ)
    (hc : 0 < c) :
    ∃ Q ⊆ R, 2 * omitted Q M ≤ N ∧
      ∀ x, Consensus M N c E ∅ x d → Within E (common Q x) x d := by
  have h (x : BooleanFunction n) : ∃ S, 2*c * failures M x S ≤ N * productions M x ∧
      (Consensus M N c E ∅ x d → Within E S x d) := by
    by_cases hs : Consensus M N c E ∅ x d
    · obtain ⟨S, hu, hv⟩ := hs
      exact ⟨S, hv, fun _ => by simpa only [Set.empty_union] using hu⟩
    · exact ⟨∅, by simp [failures_empty], fun hu => (hs hu).elim⟩
  choose D hd hu using h
  refine ⟨_, retain_subset R D, ?_, fun x hx => (hu x hx).context (retain_common R D x)⟩
  apply Nat.le_of_mul_le_mul_right _ hc
  rw [Nat.mul_right_comm]
  exact u.retain_bound D hd

theorem Traced.affordable_disagreement (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hr : R ⊆ rules n) (hd : 1 ≤ d) (hn : 0 < N) (hc : 0 < c)
    (ht : ¬ Within E ∅ t (2*d*c/N)) :
    ∃ x ∈ conflicts R t E d, ¬ Consensus M N c E ∅ x d ∧ Within E ∅ x (2*d*c/N) := by
  obtain ⟨Q, hq, hm, hu⟩ := u.recipes E d hc
  have hf := u.half_band hd hr hq hn ht
  have hp : 0 < frequency Q E d (2*d*c/N) M := by omega
  have hex : ∃ m ∈ M, InBand Q E d (2*d*c/N) m := by
    by_contra! hx
    exact hp.ne' (Multiset.countP_eq_zero.mpr hx)
  obtain ⟨m, _, x, S, hs, _, hl, hv⟩ := hex
  have he : ¬ Consensus M N c E ∅ x d := fun h => hl (hu _ h)
  refine ⟨x, ⟨fun eq => ht (eq ▸ hv), fun h => he ?_⟩, he, hv⟩
  exact ⟨common R x, by rw [Set.empty_union]; exact h, by simp [u.failures_common]⟩

/-- Every nonempty subfamily contains a function resistant to every
cheap, sufficiently accurate recipe using the rest of that subfamily. -/
def Disagree (M : Multiset (Move (Pool n))) (N c : ℕ) (E : Pool n)
    (d : ℕ) (X : Pool n) : Prop :=
  ∀ Y ⊆ X, Y.Nonempty → ∃ x ∈ Y, ¬ Consensus M N c E (Y \ {x}) x d

theorem Disagree.insert (h : Disagree M N c E d X) (he : E ⊆ U)
    (hu : ∀ y ∈ X, Derives ∅ U y) (hx : ¬ Consensus M N c U ∅ x d) :
    Disagree M N c E d (insert x X) := by
  intro Y hy hn
  by_cases hxy : x ∈ Y
  · refine ⟨x, hxy, fun hf => hx (hf.substitute he ?_)⟩
    intro y hm
    exact hu y ((Set.mem_insert_iff.mp (hy hm.1)).resolve_left hm.2)
  · exact h Y (fun y hm => (Set.mem_insert_iff.mp (hy hm)).resolve_left
      (fun eq => hxy (eq ▸ hm))) hn

theorem Traced.finish_disagree (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (hr : R ⊆ rules n) (hd : 1 ≤ d) (hn : 0 < N) (hc : 0 < c)
    {X U : Pool n} (h : Chain R t E d (2*d*c/N) X U) (hx : Disagree M N c E d X) :
    ∃ Y V, Chain R t E d (2*d*c/N) Y V ∧
      Disagree M N c E d Y ∧ Within V ∅ t (2*d*c/N) := by
  by_cases ht : Within U ∅ t (2*d*c/N)
  · exact ⟨X, U, h, hx, ht⟩
  obtain ⟨x, hm, hu, hh⟩ := u.affordable_disagreement hr hd hn hc ht
  obtain ⟨V, hv, hl, he⟩ := hh.extend
  have hlt : (conflicts R t V d).ncard < (conflicts R t U d).ncard := by
    refine Set.ncard_lt_ncard ?_
    refine (Set.ssubset_iff_of_subset (conflicts_anti hv)).mpr ⟨x, hm, fun hi => ?_⟩
    exact hi.2 ⟨V, by simp, he.context (Set.empty_subset _)⟩
  exact finish_disagree u hr hd hn hc (h.push hm hv hl he) (hx.insert h.base h.derives hu)
termination_by (conflicts R t U d).ncard

/-- A simulation bound counting only individually robust conflicts. -/
theorem Traced.individual (u : Traced R (N • {∅}) (N • {{t}}) c M)
    (E : Pool n) (hr : R ⊆ rules n) (hd : 1 ≤ d) (hn : 0 < N) (hc : 0 < c) :
    ∃ X, Separated R t E d X ∧ Disagree M N c E d X ∧
      poolCost (insert t X) ≤ E.ncard + (X.ncard + 1) * (2*d*c/N) := by
  obtain ⟨X, U, hu, hx, ht⟩ := u.finish_disagree (E := E) hr hd hn hc .nil (by simp [Disagree])
  exact ⟨X, hu.separated, hx, hu.joint ht⟩

theorem Disagree.failure_rate (h : Disagree M N c E d X) (hx : x ∈ X)
    {S : Pool n} (hs : Within E S x d) :
    N * productions M x < 2*c * failures M x S := by
  obtain ⟨y, hy, hu⟩ := h {x} (Set.singleton_subset_iff.mpr hx) (Set.singleton_nonempty _)
  obtain rfl : y = x := hy
  exact lt_of_not_ge fun he => hu ⟨S, hs.context Set.subset_union_right, he⟩

end QGCT.Batch
