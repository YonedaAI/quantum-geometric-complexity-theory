module

public import QGCT.Batch.Contexts
public import QGCT.Batch.Polynomial
public import Mathlib.Data.Finset.Powerset

/-!
# Irreducible systems with batch savings

A core is minimal for achieving a strict saving at *any* batch size.
Every move in it is indispensable in that system, even if the number of
pools and the cost are allowed to change. A strict saving forces an
internal function whose individual producer contexts suffice in one gate,
but whose common context requires more than the proposed factor. Two of
its indispensable producer contexts must be incomparable.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {n d : ℕ} {R Q : Rules (Pool n)} {t x : BooleanFunction n}

theorem Run.mono {α : Type*} {R Q : Rules α} {A B : Multiset α} {c : ℕ}
    (u : Run R A B c) (h : R ⊆ Q) : Run Q A B c := by
  induction u with
  | refl => exact .refl _
  | cons m hm Z _ ih => exact .cons m (h hm) Z ih

def Saves (R : Rules (Pool n)) (t : BooleanFunction n) (d : ℕ) : Prop :=
  ∃ N c, Run R (N • {∅}) (N • {{t}}) c ∧ d * c < N * complexity interpretation (single t)

structure Core (R : Rules (Pool n)) (t : BooleanFunction n) (d : ℕ) : Prop where
  allowed : R ⊆ rules n
  saving : Saves R t d
  minimal : ∀ Q, Q ⊂ R → ¬ Saves Q t d

theorem Saves.mono (h : Saves R t d) (hs : R ⊆ Q) : Saves Q t d := by
  obtain ⟨N, c, u, hu⟩ := h
  exact ⟨N, c, u.mono hs, hu⟩

theorem Saves.core (h : Saves R t d) (hr : R ⊆ rules n) : ∃ Q ⊆ R, Core Q t d := by
  let D := R.powerset.filter (fun Q => Saves Q t d)
  have hd : R ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Finset.Subset.rfl, h⟩
  obtain ⟨Q, hq, hm⟩ := D.exists_min_image Finset.card ⟨R, hd⟩
  obtain ⟨hu, hs⟩ := mem_filter.mp hq
  have he := mem_powerset.mp hu
  refine ⟨Q, he, he.trans hr, hs, fun P hp hv => ?_⟩
  exact (card_lt_card hp).not_ge (hm P (mem_filter.mpr ⟨mem_powerset.mpr (hp.1.trans he), hv⟩))

theorem Core.indispensable (h : Core R t d) {m : Move (Pool n)} (hm : m ∈ R) :
    ¬ Saves (R.erase m) t d := h.minimal _ (Finset.erase_ssubset hm)

theorem no_factor_iff_core : ¬ HasFactor {t} d ↔ ∃ R, Core R t d := by
  rw [no_factor_iff_saving, ← batchCost_one, singleton_cost_one]
  constructor
  · rintro ⟨N, c, _, hu, he⟩
    have h : Saves (rules n) t d := ⟨N, c, produces_iff.mp hu, he⟩
    obtain ⟨Q, _, hq⟩ := h.core Finset.Subset.rfl
    exact ⟨Q, hq⟩
  · rintro ⟨R, h⟩
    obtain ⟨N, c, u, he⟩ := h.saving.mono h.allowed
    have hn : 0 < N := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at he
      omega
    exact ⟨N, c, hn, produces_iff.mpr u, he⟩

/-- A concrete obstruction at one internal function. -/
structure Conflict (R : Rules (Pool n)) (x : BooleanFunction n) (d : ℕ) : Prop where
  nonfree : x ∉ inputs n
  producers : ∃ S, Adds R x S
  expensive : ¬ CheapFrom (common R x) x d

theorem conflict_of_expensive (h : ¬ CheapFrom (common R x) x d) : Conflict R x d := by
  refine ⟨fun hx => h ⟨∅, by simp, Derives.input hx⟩, ?_, h⟩
  by_contra! he
  exact h ⟨∅, by simp, Derives.given (fun S hs => False.elim (he S hs))⟩

theorem Core.internal (h : Core R t d) (hd : 1 ≤ d) :
    ∃ x, x ≠ t ∧ Conflict R x d := by
  obtain ⟨N, c, u, hs⟩ := h.saving
  obtain ⟨x, hx, he⟩ := expensive_internal hd h.allowed u hs
  exact ⟨x, hx, conflict_of_expensive he⟩

/-- Even with all projections supplied, the common producer context
cannot generate this function in `d` ordinary gates. -/
theorem Conflict.cost (h : Conflict R x d) {c : ℕ}
    (u : Run (rules n) {common R x ∪ inputs n} {{x}} c) : d < c :=
  lt_of_not_ge fun hc => h.expensive (cheapFrom_iff.mpr ⟨c, hc, u⟩)

/-- Every one-gate decomposition is missing an operand in at least one
productive context. This includes decompositions never used in the run. -/
theorem Conflict.missing (h : Conflict R x d) (hd : 1 ≤ d)
    (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) (he : applyGate o v = x) :
    ∃ S, Adds R x S ∧ ∃ i, v i ∉ S := by
  by_contra! hu
  have hv (i) : v i ∈ common R x := fun S hs => hu S hs i
  apply h.expensive
  refine ⟨{x}, by simpa, ?_⟩
  rw [← he] at hv ⊢
  exact Derives.gate o v rfl (fun i => Derives.given (hv i))

/-- A conflict gives genuinely incomparable producer contexts. -/
theorem Conflict.incomparable (h : Conflict R x d) (hd : 1 ≤ d) (hr : R ⊆ rules n) :
    ∃ S T, Adds R x S ∧ Adds R x T ∧ ¬ S ⊆ T ∧ ¬ T ⊆ S ∧
      CheapFrom S x 1 ∧ CheapFrom T x 1 := by
  obtain ⟨A, ha⟩ := h.producers
  let D := univ.filter (Adds R x)
  have hm : A ∈ D := mem_filter.mpr ⟨mem_univ _, ha⟩
  obtain ⟨S, hs, hu⟩ := D.exists_min_image Set.ncard ⟨A, hm⟩
  have hs' := (mem_filter.mp hs).2
  obtain ⟨o, v, hv, he⟩ := hs'.gate_witness hr
  obtain ⟨T, ht, i, hi⟩ := h.missing hd o v he
  have hn : ¬ S ⊆ T := fun he => hi (he (hv i))
  refine ⟨S, T, hs', ht, hn, ?_, hs'.cheap hr, ht.cheap hr⟩
  intro hts
  have hl := hu T (mem_filter.mpr ⟨mem_univ _, ht⟩)
  exact (Set.ncard_lt_ncard (show T ⊂ S from ⟨hts, hn⟩)).not_ge hl

/-- Failure of polynomial distortion is equivalent to irreducible
superpolynomial savings with costly internal conflicts. -/
theorem not_polynomial_iff_conflicts :
    ¬ PolynomialDistortion ↔ ∀ e m : ℕ, ∃ n ≥ m, ∃ (t x : BooleanFunction n)
      (R : Rules (Pool n)), Core R t (n^e) ∧ x ≠ t ∧ Conflict R x (n^e) := by
  rw [polynomial_iff_eventual]
  push Not
  constructor
  · intro h e m
    obtain ⟨n, hn, t, ht⟩ := h e (max m 1)
    obtain ⟨R, hr⟩ := no_factor_iff_core.mp ht
    obtain ⟨x, hx, he⟩ := hr.internal (Nat.pow_pos (by omega))
    exact ⟨n, by omega, t, x, R, hr, hx, he⟩
  · intro h e m
    obtain ⟨n, hn, t, _, R, hr, _⟩ := h e m
    exact ⟨n, hn, t, no_factor_iff_core.mpr ⟨R, hr⟩⟩

end QGCT.Batch
