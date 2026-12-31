module

public import QGCT.Gap.Charge

/-!
# Exact integer multicover formula for shared and batch cost
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n c N : ℕ} {F : Family n} {A B Z : Config n} {u : Pairs n}

theorem charge_move (F : Family n) (m : Move (Pool n)) (hm : m ∈ rules n) :
    ∃ u, Charge F m.take m.give m.cost u := by
  rcases (mem_rules m).mp hm with rfl | ⟨S,R,hs,rfl⟩ | ⟨S,R,rfl⟩ | ⟨S,o,v,hv,rfl⟩
  · refine ⟨0,?_,fun T _ => ?_⟩
    · simp only [seed,Multiset.card_zero,total_inputs,total_empty,add_zero]
      exact le_rfl
    · simp only [seed,hits_inputs,hits_empty,multiplicity_zero,add_zero]
      exact le_rfl
  · refine ⟨0,?_,fun T _ => ?_⟩
    · simpa only [Batch.discard,Multiset.card_zero,zero_add,add_zero] using total_discard F hs
    · simpa only [Batch.discard,multiplicity_zero,add_zero] using hits_discard T hs
  · refine ⟨0,?_,fun T _ => ?_⟩
    · simpa only [exchange,Multiset.card_zero,zero_add,add_zero] using (total_swap F S R).le
    · simpa only [exchange,multiplicity_zero,add_zero] using hits_swap T S R
  · exact charge_gate F S o v hv

theorem charge_run (F : Family n) (h : Run (rules n) A B c) : ∃ u, Charge F A B c u := by
  induction h with
  | refl A => exact ⟨0,by simp [Charge]⟩
  | cons m hm Z _ ih =>
    obtain ⟨u,hc,hh⟩ := charge_move F m hm
    obtain ⟨v,hd,hk⟩ := ih
    refine ⟨u+v,?_,fun T ht => ?_⟩
    · simp only [total_add,Multiset.card_add] at hd ⊢
      omega
    · have hu := hh T ht
      have hv := hk T ht
      simp only [hits_add,multiplicity_add] at hv ⊢
      omega

/-- An arbitrary reserve is allowed as long as it is returned. -/
theorem reserve_lower
    (h : Run (rules n) (Z+N • {∅}) (Z+N • {outputs F}) c) :
    ∃ u, Covers F N u ∧ N * F.card + u.card ≤ c := by
  obtain ⟨u,hc,hh⟩ := charge_run F h
  refine ⟨u,fun T ht => ?_,?_⟩
  · have hu := hh T ht
    simp only [hits_add,hits_many,hits_empty,hits_outputs ht,mul_one,mul_zero] at hu
    omega
  · simp only [total_add,total_many,total_empty,total_outputs,mul_zero] at hc
    omega

theorem batch_lower (F : Family n) (N : ℕ) :
    ∃ u, Covers F N u ∧ N * F.card + u.card ≤ batchCost (outputs F) N := by
  apply reserve_lower (Z := 0)
  simpa only [zero_add] using produces_iff.mp (batchCost_spec (outputs F) N)

def integerCost (F : Family n) (N : ℕ) : ℕ :=
  sInf {k | ∃ u, Covers F N u ∧ u.card = k}

theorem integer_attained (F : Family n) (N : ℕ) :
    ∃ u, Covers F N u ∧ u.card = integerCost F N := by
  obtain ⟨u,hu,_⟩ := batch_lower F N
  exact Nat.sInf_mem (s := {k | ∃ u, Covers F N u ∧ u.card = k}) ⟨_,u,hu,rfl⟩

theorem Covers.integer_upper (hu : Covers F N u) : integerCost F N ≤ u.card :=
  Nat.sInf_le (s := {k | ∃ u, Covers F N u ∧ u.card = k}) ⟨_,hu,rfl⟩

theorem integer_exact (F : Family n) (N : ℕ) :
    batchCost (outputs F) N = N * F.card + integerCost F N := by
  obtain ⟨u,hu,he⟩ := integer_attained F N
  obtain ⟨v,hv,hd⟩ := batch_lower F N
  exact le_antisymm (he ▸ hu.upper) ((Nat.add_le_add_left hv.integer_upper _).trans hd)

theorem ordinary_exact (F : Family n) :
    poolCost (outputs F) = F.card + integerCost F 1 := by
  simpa only [batchCost_one,one_mul] using integer_exact F 1

end QGCT.Gap.Cover
