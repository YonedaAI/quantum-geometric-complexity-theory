module

public import QGCT.Gap.Rows

/-!
# Suppressing the common bit and all signs

Normalize a restricted truth table by its value at the origin. Constants
all normalize to zero, negations have identical normal forms, and a
genuinely new binary result needs distinct nonzero normalized parents.
In particular the first gate depending nontrivially on the suppressed
bit cannot require a new normalized gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Finset

def normal (f : Bit) : Bit := fun s => f (reset s) ^^ f zero

def Mixed (f : Bit) : Prop := normal f ≠ zeroBit ∧ ∃ s, f s ≠ f (reset s)

@[simp] theorem normal_seven : normal seven = six := by
  funext s
  simp [normal, seven_zero, six]

theorem seven_mixed : Mixed seven := by
  refine ⟨by rw [normal_seven]; exact six_nonzero, pair 3 6, ?_⟩
  decide

@[simp] theorem normal_const (b : Bool) : normal (fun _ => b) = zeroBit := by
  funext s
  simp [normal, zeroBit]

theorem normal_input (i : Vertex) :
    normal (input i) = zeroBit ∨ normal (input i) ∈ I₆ := by
  by_cases hi : i = 6
  · left
    funext s
    simp [normal, input, zero, zeroBit, reset, hi]
  right
  refine (mem_six _).mpr ⟨i,hi,?_⟩
  funext s
  simp [normal, input, zero, reset, hi]

theorem not_mixed_input (i : Vertex) : ¬ Mixed (input i) := by
  rintro ⟨h,s,hs⟩
  by_cases hi : i = 6
  · exact h (by funext x; simp [normal, input, zero, zeroBit, reset, hi])
  exact hs (by simp [input, reset, hi])

theorem normal_not (f : Bit) : normal (fun s => !f s) = normal f := by
  funext s
  simp [normal]

theorem mixed_not (f : Bit) : Mixed (fun s => !f s) → Mixed f := by
  rintro ⟨h,s,hs⟩
  rw [normal_not] at h
  exact ⟨h,s,fun he => hs (congrArg Bool.not he)⟩

variable {x y z : Bit}

theorem normal_restore (f : Bit) (s : Row) :
    (normal f s ^^ f zero) = f (reset s) := by simp [normal]

theorem normal_signed (h : positiveGate z x y) :
    signed (normal z) (normal x) (normal y) := by
  obtain ⟨a,b,c,he⟩ := positive_signed h
  refine ⟨x zero ^^ a, y zero ^^ b, c ^^ z zero, fun s => ?_⟩
  rw [← Bool.xor_assoc (normal x s), ← Bool.xor_assoc (normal y s),
    normal_restore, normal_restore]
  change (z (reset s) ^^ z zero) = _
  rw [he (reset s), Bool.xor_assoc]

private theorem signed_zero (h : signed z x y) (hz : z zero = false) (hy : y zero = false)
    (hx : x = zeroBit) : z = zeroBit ∨ z = y := by
  subst x
  obtain ⟨a,b,c,he⟩ := h
  have ht := he zero
  simp only [zeroBit,hz,hy] at ht
  cases a <;> cases b <;> cases c <;> simp at ht
  all_goals first
    | (left; funext s; rw [he]; cases y s <;> rfl)
    | (right; funext s; rw [he]; cases y s <;> rfl)

private theorem signed_same (h : signed z x x) (hz : z zero = false) (hx : x zero = false) :
    z = zeroBit ∨ z = x := by
  obtain ⟨a,b,c,he⟩ := h
  have ht := he zero
  simp only [hz,hx] at ht
  cases a <;> cases b <;> cases c <;> simp at ht
  all_goals first
    | (left; funext s; rw [he]; cases x s <;> rfl)
    | (right; funext s; rw [he]; cases x s <;> rfl)

theorem normal_zero (f : Bit) : normal f zero = false := by
  have he : reset zero = zero := by funext i; simp [zero,reset]
  simp [normal,he]

theorem normal_new (h : positiveGate z x y) (hz : normal z ≠ zeroBit)
    (hx : normal z ≠ normal x) (hy : normal z ≠ normal y) :
    normal x ≠ zeroBit ∧ normal y ≠ zeroBit ∧ normal x ≠ normal y := by
  have hs := normal_signed h
  refine ⟨fun he => hy ((signed_zero hs (normal_zero _) (normal_zero _) he).resolve_left hz),
    fun he => hx ((signed_zero (signed_swap hs) (normal_zero _) (normal_zero _) he).resolve_left hz),
    fun he => ?_⟩
  rw [he] at hs
  exact hy ((signed_same hs (normal_zero _) (normal_zero _)).resolve_left hz)

theorem mixed_parent (h : positiveGate z x y) (hz : Mixed z)
    (hx : normal x ≠ zeroBit) (hy : normal y ≠ zeroBit) : Mixed x ∨ Mixed y := by
  obtain ⟨_,s,hs⟩ := hz
  by_cases he : x s = x (reset s)
  · refine Or.inr ⟨hy,s,fun hu => hs ?_⟩
    rcases h with rfl | rfl
    · simp [meetBit, he, hu]
    · simp [joinBit, he, hu]
  exact Or.inl ⟨hx,s,he⟩

end QGCT.Gap
