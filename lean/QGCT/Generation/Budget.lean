module

public import QGCT.Generation.Table

/-!
# Words with priced letters

Charges are additive along a word. Linear combinations of equally
affordable words are free, so the filtration is by weighted degree.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

variable {α W : Type*} [Fintype W] [DecidableEq W]

def spend (c : α → ℕ) (l : List α) := (l.map c).sum

def run (S : α → Matrix W W ℂ) (l : List α) := (l.map S).prod

def budget (S : α → Matrix W W ℂ) (c : α → ℕ) (d : ℕ) :=
  Submodule.span ℂ {A | ∃ l, spend c l ≤ d ∧ run S l = A}

variable {S R : α → Matrix W W ℂ} {d e : ℕ} {c : α → ℕ} {A B : Matrix W W ℂ}

theorem word (l : List α) (h : spend c l ≤ d) : run S l ∈ budget S c d :=
  Submodule.subset_span ⟨l,h,rfl⟩

theorem identity (S : α → Matrix W W ℂ) (c : α → ℕ) (d : ℕ) :
    1 ∈ budget S c d := word [] (Nat.zero_le _)

theorem step (S : α → Matrix W W ℂ) (c : α → ℕ) (a : α) :
    S a ∈ budget S c (c a) := by
  simpa [run,spend] using word (c := c) (S := S) (d := c a) [a] (by simp [spend])

theorem expand (h : d ≤ e) : budget S c d ≤ budget S c e := by
  apply Submodule.span_mono
  rintro _ ⟨l,hl,rfl⟩
  exact ⟨l,hl.trans h,rfl⟩

theorem compose (ha : A ∈ budget S c d) (hb : B ∈ budget S c e) :
    A * B ∈ budget S c (d+e) := by
  unfold budget at ha hb
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨l,hl,rfl⟩ := ha
    obtain ⟨m,hm,rfl⟩ := hb
    have hh : spend c (l ++ m) ≤ d + e := by
      simpa [spend] using Nat.add_le_add hl hm
    simpa [run] using word (S := S) _ hh
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
  | smul_left r _ _ _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ r h

theorem simulate (h : ∀ a, S a ∈ budget R c (c a)) (d : ℕ) :
    budget S c d ≤ budget R c d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hl,rfl⟩
  apply expand hl
  clear hl
  induction l with
  | nil => exact identity R c _
  | cons a l ih => exact compose (h a) ih

end QGCT.Generation
