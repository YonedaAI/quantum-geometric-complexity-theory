module

public import QGCT.Gap.TourMatching

/-!
# A shared program meeting the incidence bound

Negate the inputs outside I. Use one gate on pairs
avoiding I and two gates on the rest.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin n}

variable {F : Finset (Finset (Fin n))} {A B I J : Finset (Fin n)}

open Arc.Products

def negwire (i : Fin n) : BooleanFunction n := fun x => !(x i)

def sources (I : Finset (Fin n)) : Pool n := Set.range (fun i : ↥I => negwire i.val)

theorem source_cost (I : Finset (Fin n)) : poolCost (sources I) ≤ I.card := by
  refine (Voting.range_cost _).trans ?_
  have hu : ∀ i : ↥I, complexity interpretation (single (negwire i.val)) ≤ 1 :=
    fun i => (Arc.Products.input i.val).not.complexity_le
  simpa using sum_le_sum (s:=univ) fun i _ => hu i

theorem direct (hi : i ∈ I) (hj : j ∈ I) :
    Synthesis interpretation (sources I) {term {i,j}} 1 := by
  have he : term {i,j} = fun x => negwire i x || negwire j x := by
    funext x
    simp [pair,negwire]
  rw [he]
  have hn (k) (hk : k ∈ I) : Synthesis interpretation (sources I) {negwire k} 0 :=
    Synthesis.of_mem ⟨⟨k,hk⟩,rfl⟩
  exact (hn i hi).or (hn j hj)

def localCost (F : Finset (Finset (Fin n))) (I A : Finset (Fin n)) :=
  1 + if A ∈ touch F I then 1 else 0

theorem local_step (p : Pairs F) (I : Finset (Fin n)) (ha : A ∈ F) :
    Synthesis interpretation (sources Iᶜ) {term A} (localCost F I A) := by
  unfold localCost
  by_cases ht : A ∈ touch F I
  · rw [ite_eq_left ht]
    have hu : poolCost {term A} ≤ 1+1 := by
      change (optimalPrice n).value _ ≤ _
      rw [optimalPrice_singleton]
      exact (term_cost (card_pos.mp (by rw [p A ha]; decide))).trans (p A ha).le
    exact (Voting.pool_synthesis _ _).mono Set.Subset.rfl Set.Subset.rfl hu
  rw [ite_eq_right ht,add_zero]
  have hh : A ⊆ Iᶜ := fun i hi => mem_compl.mpr fun he =>
    ht (mem_filter.mpr ⟨ha,i,he,hi⟩)
  obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (p A ha)
  exact direct (hh (by simp)) (hh (by simp))

theorem local_sum (F : Finset (Finset (Fin n))) (I : Finset (Fin n)) :
    (∑ a : ↥F, localCost F I a.val) = F.card + (touch F I).card := by
  rw [sum_coe_sort]
  simp only [localCost,sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,
    Nat.cast_id,filter_mem_eq_inter]
  rw [inter_eq_right.mpr (show touch F I ⊆ F from filter_subset _ _)]

theorem upper (p : Pairs F) (I : Finset (Fin n)) :
    poolCost (goals F) ≤ F.card + weight F I := by
  have hh := Synthesis.iUnion (fun a : ↥F => {term a.val}) (fun a => localCost F I a.val)
    (fun a => local_step p I a.property)
  have he : (⋃ a : ↥F, ({term a.val} : Pool n)) = goals F := by
    ext f
    simp [goals,eq_comm]
  rw [he,local_sum] at hh
  have ht : poolCost (goals F) ≤ poolCost (goals F ∪ sources Iᶜ) :=
    (optimalPrice n).mono Set.subset_union_left
  have := source_cost Iᶜ
  have := ht.trans (Voting.synthesis_cost hh)
  change _ ≤ F.card + (Iᶜ.card + (touch F I).card)
  omega

theorem Pairs.upper (p : Pairs F) : poolCost (goals F) ≤ F.card + minimum F := by
  obtain ⟨I,he⟩ := minimum_spec F
  rw [← he]
  exact Tournament.upper p I

end QGCT.Gap.Library.Tournament
