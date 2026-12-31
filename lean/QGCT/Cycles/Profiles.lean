module

public import QGCT.Cycles.Carries
public import QGCT.Cycles.Normal

/-!
# A shared transport for matching visible signatures

The first stage compares two tables of visible marks. Every track has
a second possible path through a common auxiliary track. This enables
a uniform fallback at a cost of one extra rank.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

structure Tables (α I : Type*) where
  left : α → I → Bool
  right : α → I → Bool

def Balanced (D : Tables α I) (S : Set α) :=
  ∃ π : Equiv.Perm I, ∀ i, ∀ a∈S, D.left a i=D.right a (π i)

abbrev Track (I : Type*) := Option (I ⊕ I ⊕ I)

def start (i : I) : Track I := some (.inl i)
def mid (i : I) : Track I := some (.inr (.inl i))
def stop (i : I) : Track I := some (.inr (.inr i))

def entry : Option I → Track I
  | none => none
  | some i => start i

def exit : Option I → Track I
  | none => none
  | some i => stop i

def twist : Equiv.Perm (Track I) where
  toFun
    | none => none
    | some (.inl i) => stop i
    | some (.inr (.inl i)) => mid i
    | some (.inr (.inr i)) => start i
  invFun
    | none => none
    | some (.inl i) => stop i
    | some (.inr (.inl i)) => mid i
    | some (.inr (.inr i)) => start i
  left_inv x := by rcases x with _|i|i|i <;> rfl
  right_inv x := by rcases x with _|i|i|i <;> rfl

@[simp] theorem twist_entry (x : Option I) : twist.symm (entry x)=exit x := by
  cases x <;> rfl

def port (i : I) (c : Bool) := if c then stop i else start i

def touch (i : I) (c : Bool) : Stage α (Track I) where
  key x := if x=port i c then none else x
  bit _ _ := false

def bypass (L : List I) : Network α (Track I) :=
  L.flatMap (fun i => [touch i false,touch i true])

def merge : Stage α (Track I) where
  key
    | some (.inr (.inl i)) => stop i
    | x => x
  bit _ _ := false

variable [Nonempty I]

def compare (D : Tables α I) : Stage α (Track I) where
  key
    | some (.inl _) | some (.inr (.inl _)) => start (Classical.arbitrary I)
    | x => x
  bit a
    | some (.inl i) => D.left a i
    | some (.inr (.inl i)) => D.right a i
    | _ => false

def freely : Stage α (Track I) where
  key
    | some (.inr (.inl _)) => mid (Classical.arbitrary I)
    | x => x
  bit _ _ := false

def stages (D : Tables α I) (L : List I) :=
  [compare D,freely] ++ bypass (α:=α) L ++ [merge]

theorem compare_iff (D : Tables α I) (i j : I) :
    (compare D).tag S (start i)=(compare D).tag S (mid j) ↔
      ∀ a∈S, D.left a i=D.right a j := by
  simp only [Stage.tag,compare,start,mid,Prod.mk.injEq,true_and,funext_iff]
  exact ⟨fun h a ha => by simpa [ha] using h a,
    fun h a => by by_cases ha : a∈S <;> simp [ha,h]⟩

omit [Nonempty I] in
theorem track_count [Fintype I] : Fintype.card (Track I)=3*Fintype.card I+1 := by
  simp only [Track,Fintype.card_option,Fintype.card_sum]
  omega

end Profiles

end Switching

end QGCT.Cycles
