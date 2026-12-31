module

public import QGCT.Gap.TourPrice
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum

/-!
# A partial incidence matching of maximum size

Minimize the number of individually chosen vertices plus
the number of edges touching any unchosen vertex. Adding
dummy edges turns the deficiency form of Hall's inequality
into ordinary Hall.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament.Slots

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin n}

variable {α : Type} {F : Finset α} (V : α → Finset (Fin n))

def touch (F : Finset α) (I : Finset (Fin n)) :=
  F.filter fun A => ∃ i ∈ I, i ∈ V A

def weight (F : Finset α) (I : Finset (Fin n)) :=
  Iᶜ.card + (touch V F I).card

def minimum (F : Finset α) := univ.inf' univ_nonempty (weight V F)

theorem minimum_le (F : Finset α) (I : Finset (Fin n)) : minimum V F ≤ weight V F I :=
  inf'_le _ (mem_univ I)

theorem minimum_spec (F : Finset α) : ∃ I, weight V F I = minimum V F := by
  obtain ⟨I,_,he⟩ := exists_mem_eq_inf' univ_nonempty (weight V F)
  exact ⟨I,he.symm⟩

theorem minimum_bound (F : Finset α) : minimum V F ≤ n := by
  simpa [weight,touch] using minimum_le V F ∅

structure Matching (F : Finset α) where
  chosen : Finset (Fin n)
  edge : Fin n → α
  valid : ∀ i ∈ chosen, edge i ∈ F
  inside : ∀ i ∈ chosen, i ∈ V (edge i)
  distinct : ∀ i ∈ chosen, ∀ j ∈ chosen, edge i = edge j → i = j

theorem Matching.bound (M : Matching V F) : M.chosen.card ≤ minimum V F := by
  obtain ⟨I,he⟩ := minimum_spec V F
  rw [← he,weight]
  have h₁ : (M.chosen \ I).card ≤ Iᶜ.card := card_le_card fun i hi =>
    mem_compl.mpr (mem_sdiff.mp hi).2
  have h₂ : (M.chosen ∩ I).card ≤ (touch V F I).card := by
    apply card_le_card_of_injOn M.edge
    · intro i hi
      obtain ⟨hi,hj⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨M.valid i hi,i,hj,M.inside i hi⟩
    intro i hi j hj he
    exact M.distinct _ (mem_inter.mp hi).1 _ (mem_inter.mp hj).1 he
  rw [← card_sdiff_add_card_inter M.chosen I]
  exact Nat.add_le_add h₁ h₂

variable [DecidableEq α]

def options (F : Finset α) (k : ℕ) (i : Fin n) :=
  (F.filter fun A => i ∈ V A).disjSum (univ : Finset (Fin k))

theorem hall (F : Finset α) (k : ℕ) (hk : n ≤ minimum V F + k) (I : Finset (Fin n)) :
    I.card ≤ (I.biUnion (options V F k)).card := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · simp
  have hs : (touch V F I).disjSum (univ : Finset (Fin k)) ⊆ I.biUnion (options V F k) := by
    intro u hu
    rcases mem_disjSum.mp hu with ⟨A,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · obtain ⟨ha,i,hi,he⟩ := mem_filter.mp ha
      exact mem_biUnion.mpr ⟨i,hi,inl_mem_disjSum.mpr (mem_filter.mpr ⟨ha,he⟩)⟩
    exact mem_biUnion.mpr ⟨j,hj,inr_mem_disjSum.mpr ha⟩
  refine le_trans ?_ (card_le_card hs)
  rw [card_disjSum,card_univ,Fintype.card_fin]
  have hu := minimum_le V F I
  unfold weight at hu
  have := card_compl_add_card I
  rw [Fintype.card_fin] at this
  omega

theorem matching [Inhabited α] (F : Finset α) : ∃ M : Matching V F, M.chosen.card = minimum V F := by
  let k := n - minimum V F
  have hk : n ≤ minimum V F + k := by unfold k; omega
  obtain ⟨p,hp,hv⟩ := (all_card_le_biUnion_card_iff_existsInjective' (options V F k)).mp
    (hall V F k hk)
  let I := univ.filter fun i => (p i).isLeft = true
  let e := fun i => Sum.elim id (fun _ => default) (p i)
  have hl (i) (hi : i ∈ I) : Sum.inl (e i) = p i := by
    have hu := (mem_filter.mp hi).2
    unfold e
    cases h : p i with
    | inl _ => rfl
    | inr _ => simp [h] at hu
  have he (i) (hi : i ∈ I) : e i ∈ F ∧ i ∈ V (e i) := by
    have hm := hv i
    rw [← hl i hi] at hm
    exact mem_filter.mp (inl_mem_disjSum.mp hm)
  let M : Matching V F := ⟨I,e,fun i hi => (he i hi).1,fun i hi => (he i hi).2,
    fun i hi j hj h => hp ((hl i hi).symm.trans ((congrArg Sum.inl h).trans (hl j hj)))⟩
  have hb : Iᶜ.card ≤ k := by
    have hs : Iᶜ.image p ⊆ (∅ : Finset α).disjSum (univ : Finset (Fin k)) := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      cases h : p i with
      | inl a => exact (mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,by simp [h]⟩)).elim
      | inr a => exact inr_mem_disjSum.mpr (mem_univ _)
    simpa [card_image_of_injective _ hp] using card_le_card hs
  have := card_compl_add_card I
  rw [Fintype.card_fin] at this
  refine ⟨M,le_antisymm M.bound ?_⟩
  have := minimum_bound V F
  change minimum V F ≤ I.card
  unfold k at hb
  omega

end QGCT.Gap.Library.Tournament.Slots
