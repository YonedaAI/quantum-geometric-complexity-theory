module

public import QGCT.Cycles.Roll
public import Mathlib.Data.Fintype.Powerset

/-!
# One binary mark per wire suffices for every monotone visibility predicate

A forbidden set labels one pair of antipodal vertices in a double circuit.
Seeing any wire outside that set distinguishes the two laps at this pair.
One remaining indistinguishable pair permits a splice into two shorter cycles.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

variable {α I J L : Type*} {p t : ℕ}

variable [NeZero t]

namespace Laps

def mark (T : Fin t → Set α) (a : α) (x : Fin t × Bool) : Bool :=
  if a∈T x.1 then false else x.2

def pool (T : Fin t → Set α) : BinaryPool α (Fin t × Bool) (Fin t) where
  F := Prod.fst
  G x := (roll x).1
  left := mark T
  right a x := mark T a (roll x)

variable {T : Fin t → Set α} {S : Set α}

theorem source_injective (h : ∀ i, ¬ S ⊆ T i) : Function.Injective ((pool T).source S) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hij : i=j := congrArg Prod.fst he
  subst j
  obtain ⟨a,ha,hb⟩ := Set.not_subset.mp (h i)
  have hh := congrFun (congrArg Prod.snd he) a
  simp [BinaryPool.source,pool,mark,ha,hb] at hh
  rw [hh]

theorem source_splice (a : Fin t) (h : S ⊆ T a) (x : Fin t × Bool) :
    (pool T).target S x = (pool T).source S (splice a x) := by
  change (pool T).source S (roll x) = _
  unfold splice
  split
  · rename_i ha
    apply Prod.ext ha
    funext i
    by_cases hi : i∈S
    · simp [BinaryPool.source,pool,mark,ha,hi,h hi]
    simp [BinaryPool.source,hi]
  rfl

def long (h : ∀ i, ¬ S ⊆ T i) :
    PhaseCycle ((pool T).source S) ((pool T).target S) (2*t) :=
  phaseOfRows (2*t) (Nat.mul_pos (by decide) (NeZero.pos t)) roll (place ∘ Function.invFun ((pool T).source S))
    place (fun _ => ()) (fun _ => rfl)
    (fun i => congrArg place (Function.leftInverse_invFun (source_injective h) i))
    place_lt roll_place (fun _ => rfl) (fun _ _ he _ => place_injective he)

def short (a : Fin t) (h : S ⊆ T a) :
    PhaseCycle ((pool T).source S) ((pool T).target S) t :=
  phaseOfRows _ (NeZero.pos _) (splice a) (fun x => x.1.val)
    (fun x => x.1.val) (side a) (source_splice a h) (fun _ => rfl)
    (fun x => x.1.isLt) (splice_place a) (splice_side a) (splice_injective a)

end Laps

variable {M : Set α → Prop}

/-- The row type is independent of the predicate once the number of
covering sets has been fixed. Repetitions in the cover are allowed. -/
theorem one_bit_pool (T : Fin t → Set α) (hT : ∀ S, ¬ M S ↔ ∃ i, S ⊆ T i) :
    ∃ P : BinaryPool α (Fin t × Bool) (Fin t), ∀ S,
      Nonempty (PhaseCycle (P.source S) (P.target S) (if M S then 2*t else t)) := by
  refine ⟨Laps.pool T,fun S => ?_⟩
  split
  · rename_i hs
    exact ⟨Laps.long (fun i hi => (hT S).mpr ⟨i,hi⟩ hs)⟩
  rename_i hs
  obtain ⟨i,hi⟩ := (hT S).mp hs
  exact ⟨Laps.short i hi⟩

omit [NeZero t] in
theorem all_subsets_cover [Fintype α] [DecidableEq α]
    (hm : Monotone M) (he : ¬ M ∅) (ht : 2^Fintype.card α ≤ t) :
    ∃ T : Fin t → Set α, ∀ S, ¬ M S ↔ ∃ i, S ⊆ T i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Set α)≤Fintype.card (Fin t) by rw [Fintype.card_set,Fintype.card_fin];exact ht)
  let U := Function.invFun e
  let T := fun i => if M (U i) then ∅ else U i
  have hT (i) : ¬M (T i) := by unfold T;split <;> assumption
  refine ⟨T,fun S => ⟨fun hs => ⟨e S,?_⟩,?_⟩⟩
  · have hu : U (e S) = S := Function.leftInverse_invFun e.injective S
    simp [T,hu,hs]
  rintro ⟨i,hi⟩ hs
  exact hT i (hm hi hs)

/-- One fixed row type for all predicates on the same finite set. -/
theorem universal_pool [Fintype α] [DecidableEq α]
    (hm : Monotone M) (he : ¬ M ∅) (ht : 2^Fintype.card α ≤ t) :
    ∃ P : BinaryPool α (Fin t × Bool) (Fin t), ∀ S,
      Nonempty (PhaseCycle (P.source S) (P.target S) (if M S then 2*t else t)) := by
  obtain ⟨T,hT⟩ := all_subsets_cover hm he ht
  exact one_bit_pool T hT


end QGCT.Cycles
