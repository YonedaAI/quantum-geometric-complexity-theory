module

public import QGCT.Gap.BranchSupport

/-!
# One Hamming-layer transition survives restriction

The lower bound depends on one transition in a symmetric truth
table. No assumptions on monotonicity or on the other layers
are needed. In the interior, both projected functions retain
a transition, and the distinguished bit passes the strong test.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k : ℕ} {φ : ℕ → Bool}

def symmetric (n : ℕ) (φ : ℕ → Bool) : BooleanFunction n :=
  fun x => φ (BitString.weight x)

def Jump (φ : ℕ → Bool) (k : ℕ) := φ k ≠ φ (k+1)
def advance (φ : ℕ → Bool) : ℕ → Bool := fun t => φ (t+1)

theorem symmetric_support (hk : k < n) (h : Jump φ k) :
    Lower {symmetric n φ} ((n:ℝ)-1) :=
  Lower.uses (weight_uses hk _ (by
    intro x y hx hy
    simpa only [symmetric,hx,hy] using Ne.symm h))

@[simp] theorem cof_symmetric_zero (n : ℕ) (φ : ℕ → Bool) :
    cof false (symmetric (n+1) φ) = symmetric n φ := by
  funext x
  simp [cof,symmetric,weight_withBit]

@[simp] theorem cof_symmetric_one (n : ℕ) (φ : ℕ → Bool) :
    cof true (symmetric (n+1) φ) = symmetric n (advance φ) := by
  funext x
  simp [cof,symmetric,weight_withBit,advance]

theorem jump_nonconstant (hk : k < n) (h : Jump φ k) :
    symmetric n φ (prefixOnes n k) ≠ symmetric n φ (prefixOnes n (k+1)) := by
  simpa only [Jump,symmetric,prefix_weight hk.le,prefix_weight (show k+1 ≤ n from hk)] using h

theorem jump_change (hk : k ≤ n) (h : Jump φ k) :
    Change (prefixOnes n k) (symmetric (n+1) φ) := by
  simpa only [Jump,Change,cof_symmetric_zero,cof_symmetric_one,symmetric,advance,prefix_weight hk] using h

theorem symmetric_project {l r : ℝ} {i j : ℕ}
    (hi : i < n) (hj : j < n) (hu : Jump φ i) (hv : Jump (advance φ) j)
    (hl : Lower {symmetric n φ} l) (hr : Lower {symmetric n (advance φ)} r) :
    Lower {symmetric (n+1) φ} ((l+r+3)/2) := by
  have hh : Strong (prefixOnes n i) (symmetric (n+1) φ) := by
    refine ⟨jump_change hi.le hu,?_⟩
    rintro (_|_)
    · apply not_flat false (x := prefixOnes n i) (y := prefixOnes n (i+1))
      rw [cof_symmetric_zero]
      exact jump_nonconstant hi hu
    apply not_flat true (x := prefixOnes n j) (y := prefixOnes n (j+1))
    rw [cof_symmetric_one]
    exact jump_nonconstant hj hv
  exact Lower.project ⟨_,Set.mem_singleton _,hh⟩
    (by rwa [side_single,cof_symmetric_zero]) (by rwa [side_single,cof_symmetric_one])

/-- Every window of `g` edges of the truth table contains a transition. -/
def BoundedRuns (φ : ℕ → Bool) (g : ℕ) := ∀ t, ∃ i < g, Jump φ (t+i)

theorem BoundedRuns.next {g : ℕ} (h : BoundedRuns φ g) : BoundedRuns (advance φ) g := by
  intro t
  obtain ⟨i,hi,he⟩ := h (t+1)
  exact ⟨i,hi,show Jump φ (t+i+1) by rwa [show t+i+1 = t+1+i by omega]⟩

theorem BoundedRuns.jump {g : ℕ} (h : BoundedRuns φ g) (hg : g ≤ n) :
    ∃ i < n, Jump φ i := by
  obtain ⟨i,hi,he⟩ := h 0
  exact ⟨i,hi.trans_le hg,by rwa [zero_add] at he⟩

theorem runs_lower {g : ℕ} (h : BoundedRuns φ g) (hg : g ≤ n) :
    Lower {symmetric n φ} ((3*n-(g:ℝ)-2)/2) := by
  induction n, hg using Nat.le_induction generalizing φ with
  | base =>
    obtain ⟨i,hi,he⟩ := h.jump (le_refl g)
    exact (symmetric_support hi he).mono (by linarith)
  | succ n hn ih =>
    obtain ⟨i,hi,hu⟩ := h.jump hn
    obtain ⟨j,hj,hv⟩ := h.next.jump hn
    exact (symmetric_project hi hj hu hv (ih h) (ih h.next)).mono (by push_cast; linarith)

end QGCT.Gap.Slices.Branch
