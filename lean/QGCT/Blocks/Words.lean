module

public import QGCT.Torsion.Six

/-!
# The word filtration in a countable product of two-dimensional algebras

Words retain their order of multiplication. No topological closure is
taken and all linear combinations are finite.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion Module

namespace QGCT.Blocks

abbrev Chain := ℕ → Spin
abbrev Pair := Bool → Chain

def product (G : Pair) (w : List Bool) := (w.map G).prod

def words (G : Pair) (L : ℕ) :=
  Submodule.span ℂ {A | ∃ w, w.length ≤ L ∧ product G w = A}

def size (G : Pair) (L : ℕ) := finrank ℂ (words G L)

variable {G H : Pair} {L M : ℕ} {A B : Chain}

theorem include_word (G : Pair) (w : List Bool) (h : w.length ≤ L) :
    product G w ∈ words G L := Submodule.subset_span ⟨w,h,rfl⟩

theorem empty (G : Pair) (L : ℕ) : 1 ∈ words G L := include_word G [] (Nat.zero_le _)

theorem single_letter (G : Pair) (b : Bool) : G b ∈ words G 1 := by
  simpa [product] using include_word G [b] (le_refl 1)

theorem increase (h : L ≤ M) : words G L ≤ words G M := by
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

theorem join (ha : A ∈ words G L) (hb : B ∈ words G M) :
    A * B ∈ words G (L+M) := by
  unfold words at ha hb
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨w,hw,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    have hh : (w ++ v).length ≤ L + M := by simpa using Nat.add_le_add hw hv
    simpa [product] using include_word G _ hh
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

theorem power (ha : A ∈ words G L) (k : ℕ) : A ^ k ∈ words G (L * k) := by
  induction k with
  | zero => rw [pow_zero]; exact empty _ _
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact join ih ha

theorem replace_letters (h : ∀ b, G b ∈ words H 1) (L : ℕ) :
    words G L ≤ words H L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  apply increase hw
  clear hw
  induction w with
  | nil => exact empty _ _
  | cons b w ih =>
    rw [List.length_cons, Nat.add_comm]
    exact join (h b) ih

end QGCT.Blocks
