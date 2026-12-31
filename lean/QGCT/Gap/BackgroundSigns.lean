module

public import QGCT.Gap.BackgroundCost
public import QGCT.Gap.TourUpper

/-!
# Exact polarity changes when the negative inputs are demanded

Give the conditional synthesis problem both signs of a specified
set of literals. The ordinary synthesis problem must also output
their negative signs. Any subset of those coordinates may be
flipped in all requested output functions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Background.Polarity

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {H : Pool n} {W : Pool m} {φ : BitString m → BitString n}
  {A B : Multiset (Pool n)}

open Tournament Voting

variable {I J : Finset (Fin n)} {i : Fin n} {R : ℕ}

def flip (J : Finset (Fin n)) (x : BitString n) : BitString n :=
  fun i => if i ∈ J then !(x i) else x i

def initial (I : Finset (Fin n)) : Pool n := inputs n ∪ sources I

def signed (I J : Finset (Fin n)) (S : Pool n) : Pool n := transport (flip J) (sources I) S

@[simp] theorem flip_twice (J : Finset (Fin n)) (x : BitString n) : flip J (flip J x) = x := by
  funext i; by_cases he : i ∈ J <;> simp [flip,he]

theorem source_iff : f ∈ sources I ↔ ∃ i ∈ I, f = negwire i := by
  simp [sources,eq_comm]

theorem neg_distinct (n : ℕ) : Function.Injective (negwire (n:=n)) := by
  intro i j he
  by_contra hn
  have := congrFun he (fun k => decide (i = k))
  simp [negwire,hn] at this

theorem source_card (I : Finset (Fin n)) : Nat.card (sources I) = I.card := by
  have hu : Function.Injective (fun i : ↥I => negwire i.val) :=
    fun _ _ he => Subtype.ext (neg_distinct n he)
  rw [sources,Nat.card_range_of_injective hu,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem source_not_input (hf : f ∈ sources I) : f ∉ inputs n := by
  obtain ⟨i,_,rfl⟩ := source_iff.mp hf
  rintro ⟨j,he⟩
  have := congrFun he (fun _ => false)
  simp [negwire] at this

theorem initial_cost (I : Finset (Fin n)) : poolCost (initial I) ≤ I.card := by
  have hu := Slices.Lift.batch_relative (show initial I ⊆ inputs n ∪ sources I from Set.Subset.rfl) 1
  rw [batchCost_one,batchCost_one] at hu
  exact hu.trans (source_cost I)

theorem coordinate_mem (h : J ⊆ I) : coordinates (flip J) ⊆ initial I := by
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ J
  · exact Or.inr (source_iff.mpr ⟨i,h hi,by funext x; simp [flip,hi,negwire]⟩)
  exact Or.inl ⟨i,by funext x; simp [flip,hi]⟩

theorem source_flip (J : Finset (Fin n)) (hf : f ∈ sources I) :
    f ∘ flip J ∈ initial I := by
  obtain ⟨i,hi,rfl⟩ := source_iff.mp hf
  by_cases he : i ∈ J
  · exact Or.inl ⟨i,by funext x; simp [negwire,flip,he]⟩
  exact Or.inr (source_iff.mpr ⟨i,hi,by funext x; simp [negwire,flip,he]⟩)

theorem scheme (h : J ⊆ I) (S : Pool n) :
    Encoding (flip J) (flip J) (sources I) (initial I) (initial I) (signed I J S) S := by
  have hc := coordinate_mem h
  refine ⟨⟨hc,fun _ hf => source_flip J hf,fun _ hf => source_not_input hf⟩,
    Set.subset_union_left,?_,⟨hc,?_⟩,?_,by rw [source_card]; exact initial_cost _⟩
  · intro f hf
    exact Or.inr ⟨f ∘ flip J,Or.inr ⟨f,hf,rfl⟩,by funext x; simp⟩
  · rintro f (⟨i,rfl⟩|hf)
    · exact hc ⟨i,rfl⟩
    exact source_flip J hf
  exact Set.union_subset_union Set.subset_union_right Set.Subset.rfl

theorem reserve (h : J ⊆ I) (S : Pool n) (R N : ℕ) :
    Slices.Cut.reserveCost (signed I J S) R N = relative (initial I) S R N + N*I.card := by
  rw [(scheme h S).reserve,source_card]

theorem batch (h : J ⊆ I) (S : Pool n) (N : ℕ) :
    batchCost (signed I J S) N = relative (initial I) S 0 N + N*I.card := by
  rw [(scheme h S).batch,source_card]

theorem transfer (h : J ⊆ I) (S : Pool n) (a b : ℕ) :
    (∃ p : SubmodPrice n b, a + I.card*b ≤ p.value (signed I J S)) ↔
    (∃ q : SubmodPrice n b, q.value (initial I) = 0 ∧ a ≤ q.value S) := by
  rw [← source_card]
  exact (scheme h S).transfer a b

end QGCT.Gap.Library.Background.Polarity
