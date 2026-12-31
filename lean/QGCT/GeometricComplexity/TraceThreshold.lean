module

public import QGCT.GeometricComplexity.TraceRecognition
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# The strict recognition threshold is optimal

Use the two parity classes on `k + 1` coordinates. Each class has `2 ^ k`
rows. Every proper subfamily admits a permutation matching its rows, but
there is no single permutation matching all labels. Common zero rows pad the
example to each larger dimension.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.GeometricComplexity

namespace Parity

variable {k : ℕ}

/-- The product of coordinate signs, with `true` encoded by `1`. -/
def sign (x : Fin k → Bool) : ℤ :=
  ∏ i, if x i then (1 : ℤ) else -1

/-- Complete the first `k` coordinates by the test that their sign equals `ε`. -/
def rows (ε : ℤ) (x : Fin k → Bool) : Option (Fin k) → Bool
  | none => decide (sign x = ε)
  | some i => x i

def flip (i : Fin k) : Equiv.Perm (Fin k → Bool) :=
  Function.Involutive.toPerm (fun x => Function.update x i (!x i)) (by
    intro x
    simp)

@[simp] theorem flip_self (i : Fin k) (x : Fin k → Bool) : flip i x i = !x i :=
  Function.update_self _ _ _

theorem flip_other {i j : Fin k} (h : j ≠ i) (x : Fin k → Bool) : flip i x j = x j :=
  Function.update_of_ne h _ _

@[simp] theorem sign_flip (i : Fin k) (x : Fin k → Bool) : sign (flip i x) = -sign x := by
  unfold sign
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => if x j then (1 : ℤ) else -1) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, if flip i x j then (1 : ℤ) else -1) =
      ∏ j ∈ univ.erase i, if x j then (1 : ℤ) else -1 := by
    apply prod_congr rfl
    intro j hj
    rw [flip_other (mem_erase.mp hj).1]
  rw [he, flip_self, ← Int.mul_neg]
  cases x i <;> simp

/-- Even the full labelled rows on a proper subfamily match up to permutation. -/
theorem restricted_match (S : Finset (Option (Fin k))) (hs : S.card ≤ k) :
    ∃ σ : Equiv.Perm (Fin k → Bool), ∀ x, ∀ j ∈ S, rows 1 x j = rows (-1) (σ x) j := by
  have hlt : S.card < (univ : Finset (Option (Fin k))).card := by
    simpa using Nat.lt_succ_of_le hs
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
  cases a with
  | none =>
    refine ⟨Equiv.refl _, ?_⟩
    rintro x (_ | j) hj
    · exact (ha hj).elim
    · rfl
  | some i =>
    refine ⟨flip i, ?_⟩
    rintro x (_ | j) hj
    · simp [rows]
    · exact (flip_other (fun he : j = i => ha (he ▸ hj)) x).symm

/-- Only the positive class contains the row that passes all the tests. -/
theorem all_true (j : Option (Fin k)) : rows 1 (fun _ => true) j = true := by
  cases j <;> simp [rows, sign]

theorem not_all_true (x : Fin k → Bool) : ¬ ∀ j, rows (-1) x j = true := by
  intro h
  have he : x = fun _ => true := funext fun j => h (some j)
  subst x
  have hn := h none
  simp [rows, sign] at hn

end Parity

variable {X R : Type*} [Fintype X]

/-- At every dimension at or above the threshold, *all* restrictions to `k`
labels can be matched even though global matching is impossible. -/
theorem exists_incompatible_restrictions (k : ℕ) (hsize : 2 ^ k ≤ Fintype.card X) :
    ∃ f g : X → Option (Fin k) → Bool,
      (∀ S : Finset (Option (Fin k)), S.card ≤ k →
        ∃ σ : Equiv.Perm X, ∀ x, ∀ l ∈ S, f x l = g (σ x) l) ∧
      ¬ ∃ σ : Equiv.Perm X, ∀ x, f x = g (σ x) := by
  let Y := Fin (Fintype.card X - 2 ^ k)
  let e : X ≃ ((Fin k → Bool) ⊕ Y) := Fintype.equivOfCardEq (by
    simp only [Y, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    omega)
  let table (ε : ℤ) : ((Fin k → Bool) ⊕ Y) → Option (Fin k) → Bool :=
    Sum.elim (Parity.rows ε) (fun _ _ => false)
  refine ⟨table 1 ∘ e, table (-1) ∘ e, ?_, ?_⟩
  · intro S hS
    obtain ⟨σ, hσ⟩ := Parity.restricted_match S hS
    let τ := Equiv.sumCongr σ (Equiv.refl Y)
    refine ⟨(e.trans τ).trans e.symm, ?_⟩
    intro x j hj
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    cases e x with
    | inl a => exact hσ a j hj
    | inr _ => rfl
  · rintro ⟨σ, hσ⟩
    let x := e.symm (.inl fun _ => true)
    have ht : ∀ j, table (-1) (e (σ x)) j = true := by
      intro j
      have he := congrFun (hσ x) j
      simp only [Function.comp_apply] at he
      rw [← he]
      simp only [x, Equiv.apply_symm_apply]
      exact Parity.all_true j
    cases h : e (σ x) with
    | inl a =>
      rw [h] at ht
      exact Parity.not_all_true a ht
    | inr y =>
      rw [h] at ht
      exact Bool.false_ne_true (ht none)

variable [DecidableEq X]

/-- Failure of short traces to recognize the orbit. In fact even unrestricted
simultaneous GL conjugacy fails for these examples. -/
theorem exists_short_trace_collision [CommSemiring R] [CharZero R] [IsDomain R]
    (k : ℕ) (hsize : 2 ^ k ≤ Fintype.card X) :
    ∃ f g : X → Option (Fin k) → Bool,
      TracesAgreeThrough k (projectors R f) (projectors R g) ∧
      ¬ ∃ u : GL X R, Intertwines u (projectors R f) (projectors R g) := by
  obtain ⟨f, g, hlocal, hglobal⟩ := exists_incompatible_restrictions k hsize
  refine ⟨f, g, (tracesAgreeThrough_projectors_iff f g k).mpr ?_, ?_⟩
  · intro S hS
    obtain ⟨σ, hσ⟩ := hlocal S hS
    apply card_equiv σ
    intro x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h j hj => (hσ x j hj).symm.trans (h j hj),
      fun h j hj => (hσ x j hj).trans (h j hj)⟩
  · intro hu
    exact hglobal ((copyConjugate_projectors_iff f g).mp
      ((simultaneous_iff_copyConjugate f g).mp hu))

/-- Exact universal cutoff, already witnessed by `k + 1` labels. The positive
direction of `short_traces_iff_copyConjugate` permits arbitrarily many labels. -/
theorem universal_short_trace_recognition_iff [CommSemiring R] [CharZero R] [IsDomain R]
    (k : ℕ) :
    (∀ f g : X → Option (Fin k) → Bool,
      TracesAgreeThrough k (projectors R f) (projectors R g) →
        CopyConjugate (projectors R f) (projectors R g)) ↔ Fintype.card X < 2 ^ k := by
  constructor
  · intro h
    by_contra! hsize
    obtain ⟨f, g, he, hne⟩ := exists_short_trace_collision (R := R) k hsize
    exact hne ((simultaneous_iff_copyConjugate f g).mpr (h f g he))
  · intro hs f g
    exact (short_traces_iff_copyConjugate f g k hs).mp

end QGCT.GeometricComplexity
