module

public import QGCT.Gap.TourTags

/-!
# Testing first uses of the inputs with a tournament

Probe input i while holding input j to the bit assigned
by the orientation from i to j. Reversing the orientation
complements this bit. A binary gate taking two projections
can therefore show a change in at most one probe.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin n}

structure Tests (n : ℕ) where
  row : Fin n → BitString n
  skew : ∀ i j, i ≠ j → row i j ≠ row j i

def proj (i : Fin n) : BooleanFunction n := fun x => x i

theorem input (i : Fin n) : proj i ∈ inputs n := ⟨i,rfl⟩

namespace Tests

variable {A : Tests n}

def low (A : Tests n) (i : Fin n) := Function.update (A.row i) i false
def high (A : Tests n) (i : Fin n) := Function.update (A.row i) i true

def Change (A : Tests n) (i : Fin n) (f : BooleanFunction n) :=
  f (A.low i) ≠ f (A.high i)

def Read (A : Tests n) (i : Fin n) (f : BooleanFunction n) :=
  f ∉ inputs n ∧ A.Change i f

theorem input_change : A.Change i (proj j) ↔ i = j := by
  by_cases he : i = j
  · subst j; simp [Change,proj,low,high]
  simp [Change,proj,low,high,Ne.symm he,he]

theorem fresh (hf : f ∈ S) (hi : A.Change i f) (hn : i ∉ tags A.Read S) :
    f = proj i := by
  by_cases hh : f ∈ inputs n
  · obtain ⟨j,rfl⟩ := hh
    rw [input_change.mp hi]
    rfl
  exact (hn (mem_tags.mpr ⟨f,hf,hh,hi⟩)).elim

theorem binary_change (F : Bool → Bool → Bool)
    (hi : A.Change i (fun x => F (f x) (g x))) :
    A.Change i f ∨ A.Change i g := by
  by_contra! hh
  exact hi (congrArg₂ F (not_not.mp hh.1) (not_not.mp hh.2))

theorem binary_fresh (F : Bool → Bool → Bool) (hf : f ∈ S) (hg : g ∈ S)
    (hi : A.Change i (fun x => F (f x) (g x))) (hn : i ∉ tags A.Read S) :
    f = proj i ∨ g = proj i :=
  (binary_change F hi).imp (fun h => fresh hf h hn) (fun h => fresh hg h hn)

def Exclusive (F : Bool → Bool → Bool) :=
  ∀ a b, a ≠ b → F false a ≠ F true a → F b false ≠ F b true → False

theorem and_exclusive : Exclusive Bool.and := by unfold Exclusive; decide

theorem or_exclusive : Exclusive Bool.or := by unfold Exclusive; decide

theorem same (F : Bool → Bool → Bool) (hF : Exclusive F)
    (hi : A.Change i (fun x => F (proj i x) (proj j x)))
    (hj : A.Change j (fun x => F (proj i x) (proj j x))) : i = j := by
  by_contra he
  apply hF _ _ (A.skew i j he)
  · simpa [Change,proj,low,high,Ne.symm he] using hi
  simpa [Change,proj,low,high,he] using hj

theorem same_proj (A : Tests n) (hi : proj i = proj j) : i = j :=
  (input_change (A:=A)).mp (by rw [← hi,input_change])

theorem binary_bound (F : Bool → Bool → Bool) (hF : Exclusive F) (hf : f ∈ S) (hg : g ∈ S) :
    (tags A.Read (insert (fun x => F (f x) (g x)) S)).card ≤ (tags A.Read S).card + 1 := by
  apply tags_step
  intro i hi hi' j hj hj'
  rcases binary_fresh F hf hg hi.2 hi' with hu|hu <;>
    rcases binary_fresh F hf hg hj.2 hj' with hv|hv
  · exact same_proj A (hu.symm.trans hv)
  · subst f g
    exact same F hF hi.2 hj.2
  · subst f g
    exact (same F hF hj.2 hi.2).symm
  exact same_proj A (hu.symm.trans hv)

theorem gate (A : Tests n) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    (tags A.Read (insert (applyGate o v) S)).card ≤ (tags A.Read S).card + 1 := by
  cases o with
  | const b => exact tags_step fun _ hi => (hi.2 rfl).elim
  | not =>
    apply tags_step
    intro i hi hi' j hj hj'
    have hu := fresh (hf:=hv 0) (fun he => hi.2 (congrArg Bool.not he)) hi'
    have hw := fresh (hf:=hv 0) (fun he => hj.2 (congrArg Bool.not he)) hj'
    exact same_proj A (hu.symm.trans hw)
  | and => exact binary_bound Bool.and and_exclusive (hv 0) (hv 1)
  | or => exact binary_bound Bool.or or_exclusive (hv 0) (hv 1)

end Tests

end QGCT.Gap.Library.Tournament
