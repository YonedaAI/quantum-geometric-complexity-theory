module

public import QGCT.Gap.SparseCertificate

/-!
# Exact projection to bounded arity for low-support targets

As soon as the ambient input is nonempty, unused coordinates
can be restored using a projection. This costs nothing at every
batch size, including ordinary shared DAGs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Sparse

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Round (budget level)
open Balance (paid Tables mem_paid)
open Zone (Label)

variable {D : Set (Pool n)} {w : D → Label b k}

open Slices.Support (Uses live support covered)
open Slices.Lift (batch_inputs batch_relative)
open Voting (coordinates batch_substitution)

variable {m : ℕ}

def index (S : Pool n) (hm : 0 < m) (hl : (live S).card ≤ m) (i : Fin n) : Fin m :=
  if hi : i ∈ live S then Fin.castLE hl ((live S).equivFin ⟨i,hi⟩) else ⟨0,hm⟩

def restrict (S : Pool n) (hm : 0 < m) (hl : (live S).card ≤ m)
    (x : BitString m) : BitString n := x ∘ index S hm hl

def restore (S : Pool n) (hn : 0 < n) (x : BitString n) : BitString m :=
  fun j => if hj : j.val < (live S).card then x ((live S).equivFin.symm ⟨j.val,hj⟩).val
    else x ⟨0,hn⟩

def shrink (S : Pool n) (hm : 0 < m) (hl : (live S).card ≤ m) : Pool m :=
  (fun f => f ∘ restrict S hm hl) '' S

theorem recover (S : Pool n) (hn : 0 < n) (hm : 0 < m) (hl : (live S).card ≤ m)
    (hf : f ∈ paid S) : (f ∘ restrict S hm hl) ∘ restore S hn = f := by
  funext x
  change f (restrict S hm hl (restore S hn x)) = f x
  apply Slices.Support.agree
  intro i hi
  have he := Slices.Support.mem_live.mpr ⟨f,hf,hi⟩
  simp [restrict,index,he,restore,Fin.castLE]

theorem projected (S : Pool n) (hm : 0 < m) (hl : (live S).card ≤ m) (N : ℕ) :
    batchCost (shrink S hm hl) N ≤ batchCost S N := by
  have hr := batch_substitution (restrict S hm hl) S N
  have he : coordinates (restrict S hm hl) ⊆ inputs m := by
    rintro _ ⟨i,rfl⟩
    exact ⟨index S hm hl i,rfl⟩
  rw [batch_inputs he,zero_add] at hr
  exact hr

theorem exact (S : Pool n) (hn : 0 < n) (hm : 0 < m) (hl : (live S).card ≤ m) (N : ℕ) :
    batchCost (shrink S hm hl) N = batchCost S N := by
  apply le_antisymm (projected S hm hl N)
  have hs : S ⊆ inputs n ∪ (fun g => g ∘ restore S hn) '' shrink S hm hl := by
    intro f hf
    by_cases hi : f ∈ inputs n
    · exact Or.inl hi
    exact Or.inr ⟨_,⟨f,hf,rfl⟩,recover S hn hm hl ((mem_paid _ _).mpr ⟨hf,hi⟩)⟩
  have he : coordinates (restore S hn (m:=m)) ⊆ inputs n := by
    rintro _ ⟨j,rfl⟩
    by_cases hi : j.val < (live S).card
    · exact ⟨((live S).equivFin.symm ⟨j.val,hi⟩).val,funext fun x => by simp [restore,hi]⟩
    exact ⟨⟨0,hn⟩,funext fun x => by simp [restore,hi]⟩
  apply ((batch_relative hs N).trans (batch_substitution _ _ _)).trans
  rw [batch_inputs he,zero_add]

theorem price_eq (S : Pool n) (hn : 0 < n) (hm : 0 < m) (hl : (live S).card ≤ m) :
    maximumPrice (shrink S hm hl) = maximumPrice S := by
  simp only [price_eq_infimum,exact S hn hm hl]

theorem cost_eq (S : Pool n) (hn : 0 < n) (hm : 0 < m) (hl : (live S).card ≤ m) :
    poolCost (shrink S hm hl) = poolCost S := by
  simpa only [batchCost_one] using exact S hn hm hl 1

theorem projected_cost (S : Pool n) (hm : 0 < m) (hl : (live S).card ≤ m) :
    poolCost (shrink S hm hl) ≤ poolCost S := by
  simpa only [batchCost_one] using projected S hm hl 1

theorem live_single (f : BooleanFunction n) :
    (live {f}).card ≤ (support f).card := by
  apply card_le_card
  intro i hi
  obtain ⟨g,hg,he⟩ := Slices.Support.mem_live.mp hi
  obtain ⟨rfl,_⟩ := (mem_paid _ _).mp hg
  exact Slices.Support.mem_support.mpr he

end QGCT.Gap.Library.Sparse
