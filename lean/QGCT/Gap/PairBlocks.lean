module

public import QGCT.Gap.PairFlow

/-!
# Four excess uses per designated component

Work simultaneously over all seven-vertex components.
Whenever a component has only three marked vertices,
its unique small cover gives three exits from one
selector and two distinct marked vertices outside.
The argument allows arbitrary sharing across components.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {c : I × Vertex ↪ Fin n}

def linked (i j : I × Vertex) := i.1 = j.1 ∧ Edge i.2 j.2

theorem below_linked {i j : I × Vertex} (h : Below linked i j) :
    i.1 = j.1 ∧ Dominates i.2 j.2 := by
  obtain ⟨k,hk,_⟩ := escaping_neighbor i.2 i.2
  exact ⟨(h (i.1,k) ⟨rfl,hk⟩).1.symm,fun l hl => (h (i.1,l) ⟨rfl,hl⟩).2⟩

def system (c : I × Vertex ↪ Fin n) : Pattern (I × Vertex) n where
  coord := c
  edge := linked
  twins i j h k := Prod.ext (below_linked h).1
    (no_twins _ _ (below_linked h).2 (below_linked k).2)
  other i j h := by
    obtain ⟨k,hk,he⟩ := other_neighbor _ _ h.2
    exact ⟨(i.1,k),⟨rfl,hk⟩,fun hn => he (below_linked hn).2⟩
  escapes i j := by
    obtain ⟨k,hk,he⟩ := escaping_neighbor i.2 j.2
    exact ⟨(j.1,k),⟨rfl,hk⟩,fun hn => he (below_linked hn).2⟩

theorem component (M : Finset Vertex) (h : ∀ i ∉ M, ∀ j, Edge i j → j ∈ M) :
    ∃ S T J : Finset Vertex,
      (∀ i ∈ T, i ∉ M ∧ ∃ j ∈ S, Edge i j) ∧ J ⊆ M ∧
      (∀ i ∈ T ∪ J, ∀ j ∈ S, ¬ Dominates i j) ∧
      4 + S.card ≤ T.card + J.card := by
  by_cases hs : M.card ≤ 3
  · rw [cover_small M hs h]
    exact ⟨{3},{1,2,6},{4,5},by decide⟩
  exact ⟨∅,∅,M,by simp; omega⟩

variable [Fintype I]

def collect (s : I → Finset Vertex) :=
  univ.filter fun i : I × Vertex => i.2 ∈ s i.1

@[simp] theorem mem_collect {s : I → Finset Vertex} {i : I × Vertex} :
    i ∈ collect s ↔ i.2 ∈ s i.1 := by simp [collect]

theorem card_collect (s : I → Finset Vertex) : (collect s).card = ∑ i, (s i).card := by
  rw [collect,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp

variable {P : Scheme (rows (system c).coord)} {f : Wire n}

theorem blocks (ht : P.Used f) (hf : Reads (system c) f) :
    n + 4 * Fintype.card I ≤ P.gates.card + 1 := by
  let M (i : I) := univ.filter fun j => (i,j) ∈ marked P
  have hm (i : I) (j : Vertex) : j ∈ M i ↔ (i,j) ∈ marked P := by simp [M]
  have hc (i : I) (j : Vertex) (hj : j ∉ M i) (k : Vertex) (he : Edge j k) : k ∈ M i :=
    (hm _ _).mpr (marked_cover ht hf (mt (hm _ _).mpr hj) ⟨rfl,he⟩)
  choose S T J h using fun i => component (M i) (hc i)
  have hb (i : I × Vertex) (hi : i ∈ collect T) :
      i ∉ marked P ∧ ∃ j ∈ collect S, (system c).edge i j := by
    obtain ⟨hn,j,hj,he⟩ := (h i.1).1 _ (mem_collect.mp hi)
    exact ⟨mt (hm _ _).mpr hn,(i.1,j),mem_collect.mpr hj,rfl,he⟩
  have hj : collect J ⊆ marked P := fun i hi =>
    (hm _ _).mp ((h i.1).2.1 (mem_collect.mp hi))
  have hd (i : I × Vertex) (hi : i ∈ collect T ∨ i ∈ collect J) (j : I × Vertex)
      (hj : j ∈ collect S) : ¬ Below (system c).edge i j := by
    intro he
    obtain ⟨ha,hb⟩ := below_linked he
    exact (h i.1).2.2.1 _ (mem_union.mpr (hi.imp mem_collect.mp mem_collect.mp))
      j.2 (ha.symm ▸ mem_collect.mp hj) hb
  have he := count ht hf hb hj hd
  have hu := sum_le_sum (s := univ) (fun i _ => (h i).2.2.2)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_comm _ 4,sum_add_distrib,
    ← card_collect,← card_collect,← card_collect] at hu
  omega

end QGCT.Gap.PairTests
