module

public import QGCT.Catalog.SATRowLimit

/-!
# One SAT negative at each sufficiently large length

For every candidate language rejecting this word, every requested
residual error scale gives an alternative. Either its product charge
is large or many genuine yes companions with the same first name
are rejected too. The number of counted errors is a number of
distinct binary words.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Rows

open Paired

variable {t : ℕ} {i : Name d} {L : Set (List Bool)}

def errors (L : Set (List Bool)) (p : ℕ) (i : Name d) :=
  ((misses L p i).erase i).image (sample p i)

theorem errors_count (hi : sample p i i ∉ L) :
    (misses L p i).card = (errors L p i).card + 1 := by
  have hf : Function.Injective (sample p i) := by
    intro x y h
    exact (Prod.mk.inj (Errors.mistake_injective p
      (show Errors.mistake p (i,x) = Errors.mistake p (i,y) from h))).2
  rw [errors,card_image_of_injective _ hf,card_erase_add_one (show i ∈ misses L p i from mem_filter.mpr ⟨mem_univ _,hi⟩)]

theorem companions {y : List Bool} (hy : y ∈ errors L p i) :
    y.length = span d p ∧ y ∈ sat.language ∧ y ∉ L ∧
      y.take (distance d p) = (sample p i i).take (distance d p) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨hne,he⟩ := mem_erase.mp hj
  refine ⟨sample_length _ _ _,(sample_sat _ _ _).mpr (Ne.symm hne),(mem_filter.mp he).2,?_⟩
  have hl : (head i ++ middle p).length = distance d p := by simp [distance,Nat.add_assoc]
  rw [sample,sample,List.take_left' hl,List.take_left' hl]

theorem every_length (hm : 13520203 ≤ m) :
    ∃ (d p : ℕ) (i : Name d), span d p = m ∧ p ≤ 15 ∧
      (sample p i i).length = m ∧ sample p i i ∉ sat.language ∧
      ∀ t ≤ d/2, ∀ L, sample p i i ∉ L →
        (m-19-8*t)*Census.width (d-d/2) ≤ price L m ∨
          ∃ E : Finset (List Bool), 2^t ≤ E.card ∧
            ∀ y ∈ E, y.length = m ∧ y ∈ sat.language ∧ y ∉ L ∧
              y.take (distance d p) = (sample p i i).take (distance d p) := by
  obtain ⟨d,p,he,hp,hd⟩ := exact_length (show 203 ≤ m by omega)
  subst m
  obtain ⟨i,hi⟩ := common (show 100*(64+1)^2 ≤ d-d/2 by omega)
    (by omega : span d p ≤ 64*(d-d/2))
  refine ⟨d,p,i,rfl,hp,sample_length _ _ _,by simp [sample_sat],?_⟩
  intro t ht L hn
  by_cases hh : (misses L p i).card ≤ 2^t
  · have hu := hi t ht L ⟨hn,hh⟩
    rw [read_eq (by omega : t ≤ d)] at hu
    exact Or.inl hu
  rw [errors_count hn] at hh
  exact Or.inr ⟨errors L p i,by omega,fun _ hy => companions hy⟩

end Rows

end QGCT.Catalog.Split
