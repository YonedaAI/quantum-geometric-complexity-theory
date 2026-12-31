module

public import QGCT.Gap.BranchLoss

/-!
# An integer rounding rule for simultaneous local tests

A positive charge must leave slack on at least one row. This
condition survives exchanges and concatenation even when different
moves leave slack on different rows. Uniform demand at every row
then costs an additional whole unit, at any positive batch size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ}

abbrev Test (n : ℕ) := BitString n → BooleanFunction (n+1) → Prop
abbrev State (n : ℕ) := Multiset (Pool (n+1))

def Has (P : Test n) (x : BitString n) (S : Pool (n+1)) := ∃ f ∈ S, P x f

def mark (P : Test n) (x : BitString n) (S : Pool (n+1)) : ℕ :=
  if Has P x S then 1 else 0

def count (P : Test n) (x : BitString n) (A : State n) := (A.map (mark P x)).sum

structure Fee (P : Test n) (A B : State n) (d : ℕ) : Prop where
  each : ∀ x, count P x B ≤ count P x A + d
  total : 0 < n → ∑ x, count P x B ≤ (∑ x, count P x A) + (2^n-1)*d

variable {P : Test n} {x : BitString n} {S T : Pool (n+1)} {f : BooleanFunction (n+1)}
  {A B C : State n} {d e N : ℕ}

@[simp] theorem count_add (P : Test n) (x : BitString n) (A B : State n) :
    count P x (A+B) = count P x A + count P x B := by simp [count]

@[simp] theorem count_single (P : Test n) (x : BitString n) (S : Pool (n+1)) :
    count P x {S} = mark P x S := by simp [count]

@[simp] theorem count_copies (P : Test n) (x : BitString n) (S : Pool (n+1)) (N : ℕ) :
    count P x (N • {S}) = N*mark P x S := by
  simp [count,Multiset.map_nsmul,Multiset.sum_nsmul]

theorem Has.mono (h : Has P x S) (hs : S ⊆ T) : Has P x T := by
  obtain ⟨f,hf,hp⟩ := h
  exact ⟨f,hs hf,hp⟩

theorem mark_le (h : Has P x T → Has P x S) : mark P x T ≤ mark P x S := by
  by_cases hh : Has P x T
  · simp [mark,hh,h hh]
  simp [mark,hh]

theorem mark_square (P : Test n) (x : BitString n) (S T : Pool (n+1)) :
    mark P x (S ∪ T) + mark P x (S ∩ T) ≤ mark P x S + mark P x T := by
  by_cases hh : Has P x S
  · exact Nat.add_le_add (by simp [mark,hh]; split <;> decide)
      (mark_le fun h => h.mono Set.inter_subset_right)
  rw [add_comm]
  refine Nat.add_le_add (mark_le ?_) (mark_le ?_)
  · exact fun h => h.mono Set.inter_subset_left
  rintro ⟨f,hf,hp⟩
  exact ⟨f,hf.resolve_left (fun hs => hh ⟨f,hs,hp⟩),hp⟩

theorem Fee.trans (h : Fee P A B d) (k : Fee P B C e) : Fee P A C (d+e) := by
  constructor
  · intro x
    have := h.each x
    have := k.each x
    omega
  intro hn
  rw [Nat.mul_add]
  have := h.total hn
  have := k.total hn
  omega

theorem Fee.right (h : Fee P A B d) (Z : State n) : Fee P (A+Z) (B+Z) d := by
  constructor
  · intro x
    simp only [count_add]
    have := h.each x
    omega
  intro hn
  simp only [count_add,sum_add_distrib]
  have := h.total hn
  omega

theorem Fee.zero (h : ∀ x, count P x B ≤ count P x A) : Fee P A B 0 :=
  ⟨fun x => h x,fun _ => by simpa using sum_le_sum (s := univ) (fun x _ => h x)⟩

theorem Fee.zero_single (h : ∀ x, Has P x T → Has P x S) : Fee P {S} {T} 0 :=
  Fee.zero (by simpa only [count_single] using fun x => mark_le (h x))

theorem Fee.add_wire (h : ∀ x, P x f → ¬Has P x S → 0 < d)
    (hu : (∀ x, P x f ∧ ¬Has P x S) → 1 < d) : Fee P {S} {insert f S} d := by
  have he (x) : Has P x (insert f S) ↔ P x f ∨ Has P x S := by simp [Has]
  have hh (x) : count P x {insert f S} ≤ count P x {S}+1 := by
    simp only [count_single,mark]
    split_ifs <;> decide
  have ht (x) : count P x {insert f S} ≤ count P x {S}+d := by
    simp only [count_single,mark,he]
    by_cases hu : Has P x S
    · simp [hu]
    by_cases hf : P x f
    · simp [hf,hu]; exact h x hf hu
    simp [hf,hu]
  refine ⟨ht,fun hn => ?_⟩
  have hc : Fintype.card (BitString n) = 2^n := by simp [BitString]
  have hp := Nat.one_lt_two_pow hn.ne'
  by_cases hd : d = 0
  · simpa [hd] using sum_le_sum (s := univ) (fun x _ => ht x)
  by_cases hu' : 1 < d
  · have hl := sum_le_sum (s := univ) (fun x _ => hh x)
    simp only [sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,Nat.mul_one] at hl
    have := Nat.mul_le_mul_left (2^n-1) (show 2 ≤ d from hu')
    omega
  have hx : ∃ x, count P x {insert f S} < count P x {S}+1 := by
    by_contra! hs
    apply hu' (hu ?_)
    intro x
    specialize hs x
    simp only [count_single,mark,he] at hs
    by_cases h₁ : Has P x S
    · simp [h₁] at hs
    by_cases h₂ : P x f
    · exact ⟨h₂,h₁⟩
    simp [h₁,h₂] at hs
  obtain ⟨x,hx⟩ := hx
  have hl := sum_lt_sum (s := univ) (fun x _ => hh x) ⟨x,mem_univ _,hx⟩
  simp only [sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,Nat.mul_one] at hl
  rw [show d = 1 by omega, Nat.mul_one]
  omega

theorem Fee.lower (h : Fee P (N • {∅}) (N • {S}) d) (hx : Has P x S) : N ≤ d := by
  simpa [mark,hx,show ¬Has P x ∅ by simp [Has]] using h.each x

theorem Fee.all_rows (h : Fee P (N • {∅}) (N • {S}) d) (hn : 0 < n)
    (he : ∀ x, Has P x S) : 2^n*N ≤ (2^n-1)*d := by
  have hc : Fintype.card (BitString n) = 2^n := by simp [BitString]
  simpa [mark,he,show ∀ x, ¬Has P x ∅ by simp [Has],hc] using h.total hn

theorem Fee.uniform (h : Fee P (N • {∅}) (N • {S}) d) (hp : 0 < N) (hn : 0 < n)
    (he : ∀ x, Has P x S) : N+1 ≤ d := by
  have hh := h.all_rows hn he
  by_contra! hd
  have hu := hh.trans (Nat.mul_le_mul_left (2^n-1) (show d ≤ N by omega))
  rw [Nat.sub_mul,Nat.one_mul] at hu
  have := Nat.mul_pos (Nat.two_pow_pos n) hp
  omega

end QGCT.Gap.Slices.Branch
