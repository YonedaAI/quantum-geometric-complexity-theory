module

public import QGCT.Cycles.SignedUniversal

/-!
# Coefficient support for critical sets omitting a single mark

The permitted omission set R specifies the minimal accepting sets.
The only free coefficients are at those sets and at the full set.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Codim
variable {R T : Finset α} {a b : α → ℤ} {z : ℤ}

def face (i : α) := univ.erase i

def covers (R : Finset α) (S : Set α) :=
  ∃ i∈R, (face i:Set α) ⊆ S

def linear (R : Finset α) (a : α → ℤ) (z : ℤ) (T : Finset α) : ℤ :=
  (if T=univ then z else 0) + ∑ i∈R, if T=face i then a i else 0

def gap (R : Finset α) (a : α → ℤ) (z : ℤ) (T : Finset α) : ℤ :=
  z + ∑ i∈R, if i∈T then 0 else a i

theorem face_ne (i : α) : face i≠univ :=
  fun h => (notMem_erase i univ) (show i∈face i from by rw [h]; exact mem_univ _)

theorem face_le {i j : α} (h : face i⊆face j) : i=j := by
  by_contra hn
  exact notMem_erase j univ (h (mem_erase.mpr ⟨Ne.symm hn,mem_univ _⟩))

theorem face_injective : Function.Injective (face (α:=α)) :=
  fun _ _ h => face_le (le_of_eq h)

theorem above_face {i : α} (h : face i ⊆ T) : T=univ ∨ T=face i := by
  by_cases hi : i∈T
  · left
    exact Subset.antisymm (subset_univ _) (fun j _ => by
      by_cases hj : j=i
      · rwa [hj]
      exact h (mem_erase.mpr ⟨hj,mem_univ _⟩))
  exact .inr (Subset.antisymm (subset_erase.mpr ⟨subset_univ _,hi⟩) h)

theorem face_nonempty (hm : 2≤Fintype.card α) (i : α) : face i≠∅ := by
  have hc := card_erase_of_mem (mem_univ i)
  rw [card_univ] at hc
  intro h
  unfold face at h
  rw [h,card_empty] at hc
  omega

theorem linear_top (R : Finset α) (a : α → ℤ) (z : ℤ) : linear R a z univ=z := by
  simp [linear,Ne.symm (face_ne _)]

theorem linear_face {i : α} (hi : i∈R) :
    linear R a z (face i)=a i := by
  simp [linear,face_ne,face_injective.eq_iff,hi]

theorem linear_zero (ht : T≠univ) (h : ∀ i∈R, T≠face i) :
    linear R a z T=0 := by
  rw [linear,ite_eq_right ht,zero_add]
  exact sum_eq_zero fun i hi => ite_eq_right (h i hi)

theorem linear_empty (hm : 2≤Fintype.card α) : linear R a z ∅=0 := by
  apply linear_zero
  · intro he
    have hc := congrArg Finset.card he
    rw [card_empty,card_univ] at hc
    omega
  exact fun i _ => (face_nonempty hm i).symm

theorem linear_generates (hr : R.Nonempty) (ha : ∀ i∈R, a i≠0) :
    Generates (linear R a z) (covers R) := by
  intro S
  constructor
  · rintro ⟨i,hi,hs⟩
    exact ⟨face i,hs,by rw [linear_face hi]; exact ha i hi⟩
  rintro ⟨T,ht,hn⟩
  by_cases he : T=univ
  · obtain ⟨i,hi⟩ := hr
    subst T
    exact ⟨i,hi,fun j _ => ht (mem_univ j)⟩
  by_contra hc
  exact hn (linear_zero he (fun i hi he' => hc ⟨i,hi,he' ▸ ht⟩))

theorem linear_of_generates {c : Weights α} (hg : Generates c (covers R)) :
    (∀ i∈R, c (face i)≠0) ∧ c=linear R (fun i => c (face i)) (c univ) := by
  constructor
  · intro i hi
    obtain ⟨U,hu,hn⟩ := (hg (face i)).mp ⟨i,hi,Set.Subset.rfl⟩
    obtain ⟨j,hj,hj'⟩ := (hg U).mpr ⟨U,Set.Subset.rfl,hn⟩
    have he := face_le (i:=j) (j:=i) (Set.Subset.trans hj' hu)
    subst j
    have h' : U=face i := Subset.antisymm hu hj'
    rwa [← h']
  funext T
  by_cases ht : T=univ
  · subst T
    rw [linear_top]
  by_cases he : ∃ i∈R, T=face i
  · obtain ⟨i,hi,rfl⟩ := he
    rw [linear_face hi]
  rw [linear_zero ht (by simpa using he)]
  by_contra hn
  obtain ⟨i,hi,h⟩ := (hg T).mpr ⟨T,Set.Subset.rfl,hn⟩
  exact he ⟨i,hi,(above_face h).resolve_left ht⟩

theorem linear_mass (R : Finset α) (a : α → ℤ) (z : ℤ) :
    mass (transform (linear R a z))=∑ T, |gap R a z T| := by
  rw [mass_transform]
  apply sum_congr rfl
  intro T _
  apply congrArg abs
  simp only [linear,Finset.sum_add_distrib]
  rw [sum_comm (s:=univ.filter (fun U : Finset α => T⊆U)) (t:=R)]
  simp [gap,Finset.sum_ite_eq']
  simp [face,subset_erase]

end Codim

end Signed

end Switching

end QGCT.Cycles
