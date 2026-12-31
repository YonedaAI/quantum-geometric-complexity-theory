module

public import QGCT.Gap.Clauses

/-!
# Finding a smallest pool by free comparisons

A sequence of pairwise comparisons gives one pool containing precisely
the functions that occurred everywhere. All marginal occurrence counts
are unchanged. Actual configurations contain the free inputs throughout.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Finset Batch

variable {n c d : ℕ} {A B C : Config n} {S T : Pool n} {f : BooleanFunction n}

def occ (A : Config n) (f : BooleanFunction n) : ℕ := A.countP (fun S => f ∈ S)

@[simp] theorem occ_zero (f : BooleanFunction n) : occ 0 f = 0 := by simp [occ]

@[simp] theorem occ_add (A B : Config n) (f : BooleanFunction n) :
    occ (A+B) f = occ A f + occ B f := by simp [occ, Multiset.countP_add]

@[simp] theorem occ_one (S : Pool n) (f : BooleanFunction n) :
    occ {S} f = if f ∈ S then 1 else 0 := by
  change occ (S ::ₘ 0) f = _
  rw [occ,Multiset.countP_cons]
  simp

@[simp] theorem occ_many (N : ℕ) (A : Config n) (f : BooleanFunction n) :
    occ (N • A) f = N * occ A f := Multiset.countP_nsmul _ _ _

theorem occ_le (A : Config n) (f : BooleanFunction n) : occ A f ≤ A.card :=
  Multiset.countP_le_card _ _

theorem occ_full (A : Config n) (f : BooleanFunction n) :
    occ A f = A.card ↔ ∀ S ∈ A, f ∈ S := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons S A ih =>
    have hl := occ_le A f
    rw [← Multiset.singleton_add, occ_add, occ_one, Multiset.card_add, Multiset.card_singleton]
    simp only [Multiset.mem_add, Multiset.mem_singleton]
    by_cases hs : f ∈ S
    · rw [ite_eq_left hs]
      grind
    · rw [ite_eq_right hs]
      grind

def total (F : Family n) (A : Config n) := ∑ T ∈ F, occ A (target T)

theorem total_le (F : Family n) (A : Config n) : total F A ≤ A.card * F.card := by
  rw [Nat.mul_comm]
  simpa [total] using sum_le_sum (s := F) (fun T _ => occ_le A (target T))

@[simp] theorem total_add (F : Family n) (A B : Config n) :
    total F (A+B) = total F A + total F B := by simp [total, sum_add_distrib]

@[simp] theorem total_many (F : Family n) (A : Config n) (N : ℕ) :
    total F (N • A) = N * total F A := by simp [total, mul_sum]

@[simp] theorem total_empty (F : Family n) : total F {∅} = 0 := by simp [total]

@[simp] theorem total_outputs (F : Family n) : total F {outputs F} = F.card := by
  unfold total
  rw [sum_const_nat (m := 1) (fun _ ht => by simp [mem_outputs ht]),Nat.mul_one]

def Stage (A B : Config n) (c : ℕ) :=
  Run (rules n) (A.map ready) (B.map ready) c

namespace Stage

theorem refl (A : Config n) : Stage A A 0 := Run.refl _

theorem trans (h : Stage A B c) (k : Stage B C d) : Stage A C (c+d) := Run.trans h k

theorem card (h : Stage A B c) : B.card = A.card := by
  simpa using Run.card h (conservative n)

theorem right (h : Stage A B c) (Z : Config n) : Stage (A + Z) (B + Z) c := by
  simp only [Stage,Multiset.map_add]
  exact Run.right h _

theorem left (h : Stage A B c) (Z : Config n) : Stage (Z + A) (Z + B) c := by
  simp only [Stage,Multiset.map_add]
  exact Run.left h _

theorem swap (S T : Pool n) : Stage ({S} + {T}) ({S ∪ T} + {S ∩ T}) 0 := by
  simp only [Stage,Multiset.map_add,Multiset.map_singleton,← ready_union,← ready_inter]
  exact exchange_run _ _

theorem build (h : Build S T c) : Stage {S} {T} c := by
  simp only [Stage,Multiset.map_singleton]
  exact h

end Stage

theorem occ_swap (S T : Pool n) (f : BooleanFunction n) :
    occ ({S ∪ T} + {S ∩ T}) f = occ ({S} + {T}) f := by
  simp only [occ_add,occ_one,Set.mem_union,Set.mem_inter_iff]
  split_ifs <;> grind

theorem smallest_aux (S : Pool n) (A : Config n) :
    ∃ T B, Stage ({S} + A) ({T} + B) 0 ∧
      (∀ f, occ ({T}+B) f = occ ({S}+A) f) ∧ (∀ f, f ∈ T ↔ ∀ U ∈ ({S}+A : Config n), f ∈ U) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨S,0,.refl _,fun _ => rfl,by simp⟩
  | cons U A ih =>
    obtain ⟨T,B,hu,he,ht⟩ := ih
    have hh := (Stage.swap U T).right B
    rw [add_comm ({U ∪ T} : Config n), add_assoc, add_assoc] at hh
    have hs := (hu.left {U}).trans hh
    rw [← Multiset.singleton_add, add_left_comm ({S} : Config n)]
    refine ⟨_,_,hs,fun f => ?_,fun f => ?_⟩
    · have hm := occ_swap U T f
      have hf := he f
      simp only [occ_add] at hm hf ⊢
      omega
    · rw [Set.mem_inter_iff,ht]
      simp only [Multiset.mem_add,Multiset.mem_singleton]
      grind

theorem smallest (A : Config n) (hA : 0 < A.card) :
    ∃ S B, Stage A ({S}+B) 0 ∧ (∀ f, occ ({S}+B) f = occ A f) ∧
      ∀ f, f ∈ S ↔ occ A f = A.card := by
  induction A using Multiset.induction_on with
  | empty => simp at hA
  | cons S A _ =>
    rw [← Multiset.singleton_add]
    simpa only [occ_full] using smallest_aux S A

end QGCT.Gap.Cover
