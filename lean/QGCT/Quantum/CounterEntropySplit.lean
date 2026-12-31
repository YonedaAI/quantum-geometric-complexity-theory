module

public import QGCT.Quantum.CounterEntropyResidual

/-!
# Splitting a dense block by the order of first occurrence
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {S : Finset J}

lemma first_group [DecidableEq J] (e : J → ℕ) (hi : Function.Injective e) (hk : k ≤ S.card) :
    ∃ A ⊆ S, A.card = k ∧ ∀ i ∈ A, ∀ j ∈ S \ A, e i < e j := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi',he⟩ := exists_min_image S e (card_pos.mp (by omega))
    have hk' : k ≤ (S.erase i).card := by rw [card_erase_of_mem hi'];omega
    obtain ⟨A,ha,hc,hu⟩ := ih hk'
    have hn : i ∉ A := fun h => notMem_erase i S (ha h)
    refine ⟨insert i A,insert_subset hi' (ha.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hn,hc]
    intro u hu' j hj
    obtain ⟨hj',hn'⟩ := mem_sdiff.mp hj
    have ne : j ≠ i := fun h => hn' (mem_insert.mpr (.inl h))
    rcases mem_insert.mp hu' with rfl|h
    · exact lt_of_le_of_ne (he _ hj') (fun h => ne (hi h).symm)
    exact hu _ h _ (mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨ne,hj'⟩,fun a => hn' (mem_insert_of_mem a)⟩)

lemma bucket (e : J → ℕ) (he : ∀ i, e i < 20*d) (S : Finset J) (hd : 0 < d) :
    ∃ R ⊆ S, S.card ≤ 20*R.card ∧ ∀ i ∈ R, ∀ j ∈ R, e j < e i + d := by
  let c (i : J) : Fin 20 := ⟨e i/d,(Nat.div_lt_iff_lt_mul hd).mpr (he i)⟩
  let F (t : Fin 20) := S.filter fun i => c i = t
  obtain ⟨t,_,hm⟩ := exists_max_image univ (fun j => (F j).card) univ_nonempty
  refine ⟨F t,filter_subset _ _,?_,?_⟩
  · have hs : ∑ j, (F j).card = S.card := by
      simpa [F] using sum_fiberwise S c (fun _ => (1:ℕ))
    have hh := sum_le_sum (s:=univ) hm
    rwa [hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  intro i hi j hj
  have h : e j/d = e i/d := congrArg Fin.val
    ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
  have h₁ := Nat.mod_add_div (e j) d
  rw [h] at h₁
  have h₂ := Nat.mod_add_div (e i) d
  have h₃ := Nat.mod_lt (e j) hd
  omega


end QGCT.Quantum.CounterEntropy
