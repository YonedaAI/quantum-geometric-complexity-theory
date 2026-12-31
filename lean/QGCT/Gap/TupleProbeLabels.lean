module

public import QGCT.Gap.TupleProbeExact

/-!
# New service on a label

For each label count a new rising record or a new live truth
table. At a single gate these two events cannot coincide at
the same label. A binary gate can introduce at most one new
record of meeting a smaller label.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}

variable {o : Op} {w : Fin (signature.Arity o) → BooleanFunction (n+(k+1))}

def fresh (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) (i : Fin (k+1)) :=
  Cut.Live (pin n (mark i)) z ∧ z ∘ pin n (mark i) ∉ images U

def starts (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) (b : Bool) (i : Fin (k+1)) :=
  records z (i,b) ∧ (i,b) ∉ marks U

def newTables (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) :=
  univ.filter (fresh U z)

def newMarks (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) (b : Bool) :=
  univ.filter (starts U z b)

def tasks (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) :=
  newTables U z ∪ newMarks U z true

@[simp] theorem mem_newTables : i ∈ newTables U z ↔ fresh U z i := by simp [newTables]

@[simp] theorem mem_newMarks {b : Bool} : i ∈ newMarks U z b ↔ starts U z b i := by
  simp [newMarks]

theorem sees_parent (h : sees (applyGate o w) i) : ∃ j, sees (w j) i := by
  by_contra! hn
  apply h
  funext x
  have he j : w j (pin n (mark i) x) = w j (pin n (blank k) x) :=
    congrFun (not_ne_iff.mp (hn j)) _
  cases o with
  | const => rfl
  | not => exact congrArg Bool.not (he 0)
  | and => exact congrArg₂ Bool.and (he 0) (he 1)
  | or => exact congrArg₂ Bool.or (he 0) (he 1)

theorem disjoint_labels (hw : ∀ i, w i ∈ U) :
    Disjoint (newTables U (applyGate o w)) (newMarks U (applyGate o w) true) := by
  rw [disjoint_left]
  intro i h₁ h₂
  obtain ⟨hl,hn⟩ := mem_newTables.mp h₁
  obtain ⟨⟨hs,_⟩,hh⟩ := mem_newMarks.mp h₂
  obtain ⟨j,hj⟩ := sees_parent hs
  have hv := live_parents hw hl (fun h => hn ⟨i,h⟩) j
  exact hh (mem_marks.mpr ⟨_,hw j,hj,hv⟩)

theorem meet (hx : x ∈ U) (hi : sees x i) (hj : sees x j) (h : j < i) :
    (i,false) ∈ marks U := mem_marks.mpr ⟨_,hx,hi,j,h,hj⟩

theorem arity_two (o : Op) : signature.Arity o ≤ 2 := by cases o <;> decide +revert

theorem three {a b c : Fin (signature.Arity o)} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : False := by
  have := arity_two o
  omega

theorem first_meet (hw : ∀ i, w i ∈ U) (hi : starts U (applyGate o w) false i)
    (hj : starts U (applyGate o w) false j) (h : i < j) : False := by
  obtain ⟨⟨hi,⟨l,hl,hs⟩⟩,ni⟩ := hi
  obtain ⟨⟨hj,_⟩,nj⟩ := hj
  obtain ⟨a,ha⟩ := sees_parent hi
  obtain ⟨b,hb⟩ := sees_parent hs
  obtain ⟨c,hc⟩ := sees_parent hj
  apply three (a:=a) (b:=b) (c:=c)
  · rintro rfl
    exact ni (meet (hw a) ha hb hl)
  · rintro rfl
    exact nj (meet (hw a) hc ha h)
  rintro rfl
  exact nj (meet (hw b) hc hb (hl.trans h))

theorem joins_le_one (hw : ∀ i, w i ∈ U) : (newMarks U (applyGate o w) false).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  rw [mem_newMarks] at hi hj
  exact le_antisymm (le_of_not_gt (first_meet hw hj hi)) (le_of_not_gt (first_meet hw hi hj))


end Probe

end QGCT.Gap.Tuple
