module

public import QGCT.Gap.PromiseSpectrum

/-!
# A lower bound on the first two Hamming layers of the terms

Only the rows at which zero or one of the old function
and the new seven-bit predicates is true are prescribed.
On those rows the target must mark exactly one true term.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {T : Tests r} {U : Tests n} {p : Program signature n k}

variable {F : Wire (r+7*m)}

def activity (g : Wire r) : (m : ℕ) → BitString (r+7*m) → ℕ
  | 0, x => (g x).toNat
  | m+1, x =>
    (seven (left (next (r+7*m)) x)).toNat +
      activity g m (right (next (r+7*m)) x)

theorem zero_iff (g : Wire r) (m : ℕ) (x : BitString (r+7*m)) :
    x ∈ (expand (full g) m).zeros ↔ activity g m x = 0 := by
  induction m with
  | zero => simp [expand,full,activity]
  | succ m ih =>
    rw [expand,activity]
    change (_ = false ∧ _ ∈ _) ↔ _ = 0
    rw [ih]
    simp

theorem one_iff (g : Wire r) (m : ℕ) (x : BitString (r+7*m)) :
    x ∈ (expand (full g) m).ones ↔ activity g m x = 1 := by
  induction m with
  | zero => simp [expand,full,activity]
  | succ m ih =>
    rw [expand,activity]
    change ((_ = true ∧ _ ∈ _) ∨ (_ = false ∧ _ ∈ _)) ↔ _ = 1
    rw [zero_iff,ih]
    cases seven (left (next (r+7*m)) x) <;> simp

theorem chain_iff (g : Wire r) (m : ℕ) (x : BitString (r+7*m)) :
    chain g m x = false ↔ activity g m x = 0 := by
  induction m with
  | zero => simp [chain,activity]
  | succ m ih =>
    rw [chain,activity]
    simp [joined,ih]

def testSet (g : Wire r) (m : ℕ) :=
  univ.filter (fun x => activity g m x ≤ 1)

theorem test_iff : Passes (expand (full g) m) F ↔
    ∀ x ∈ testSet g m, F x = chain g m x := by
  have hc := (passes_full g).chain m
  constructor
  · intro hp x hx
    have ha := (mem_filter.mp hx).2
    rcases Nat.eq_zero_or_pos (activity g m x) with h|h
    · have hh := (zero_iff _ _ _).mpr h
      exact (hp.zero _ hh).trans (hc.zero _ hh).symm
    have hh := (one_iff g m x).mpr (by omega)
    exact (hp.one _ hh).trans (hc.one _ hh).symm
  intro h
  constructor
  · intro x hx
    have ht : x ∈ testSet g m := by simp [testSet,(zero_iff _ _ _).mp hx]
    exact (h x ht).trans (hc.zero _ hx)
  intro x hx
  have ht : x ∈ testSet g m := by simp [testSet,(one_iff _ _ _).mp hx]
  exact (h x ht).trans (hc.one _ hx)

theorem tested (hg : ¬ Static g) (h : ∀ x ∈ testSet g m, F x = chain g m x) :
    poolCost {g} + 11*m ≤ poolCost {F} ∧ binarySize g + 11*m ≤ binarySize F ∧
      ∀ k b t, GateCounts F k b t → GateCounts (chain g m) k b t :=
  ⟨completion_pool hg (test_iff.mpr h),completion_binary hg (test_iff.mpr h),
    fun _ _ _ => dominates hg (test_iff.mpr h)⟩

theorem by_count (g : Wire r) (m : ℕ) {w : ℕ → Bool} (h₀ : w 0 = false) (h₁ : w 1 = true) :
    Passes (expand (full g) m) (w ∘ activity g m) :=
  ⟨fun _ h => by rw [Function.comp_apply,(zero_iff _ _ _).mp h,h₀],
    fun _ h => by rw [Function.comp_apply,(one_iff _ _ _).mp h,h₁]⟩

theorem exactly_one (hg : ¬ Static g) (m : ℕ) :
    poolCost {g} + 11*m ≤ poolCost {fun x => decide (activity g m x = 1)} :=
  completion_pool hg (by_count _ _ (w:=fun k => decide (k = 1)) rfl rfl)

theorem odd (hg : ¬ Static g) (m : ℕ) :
    poolCost {g} + 11*m ≤ poolCost {fun x => decide (activity g m x % 2 = 1)} :=
  completion_pool hg (by_count _ _ (w:=fun k => decide (k % 2 = 1)) rfl rfl)

end QGCT.Gap.PairTests.Isolation.Promise
