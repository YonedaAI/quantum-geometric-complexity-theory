module

public import QGCT.Gap.TupleProbeBound

/-!
# A circuit obstruction without charging arithmetic

To make a savings, at least one wire must mix addresses and
supply a genuinely new service. This can be read off from
the individual sections and whether earlier wires had ever
delivered variation at that label.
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

def changes (z : BooleanFunction (n+(k+1))) (i : Fin (k+1)) :=
  sees z i ∨ Cut.Live (pin n (mark i)) z

def serves (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) (i : Fin (k+1)) :=
  Cut.Live (pin n (mark i)) z ∧
    ((∀ x ∈ U, ∀ j, x ∘ pin n (mark j) ≠ z ∘ pin n (mark i)) ∨
      (sees z i ∧ ∀ x ∈ U, sees x i → ¬ Cut.Live (pin n (mark i)) x))

def Mixed (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) :=
  (∃ l, sees z l) ∧ ∃ i, serves U z i ∧ ∃ j ≠ i, changes z j

theorem served : i ∈ tasks U z ↔ serves U z i := by
  rw [tasks,mem_union,mem_newTables,mem_newMarks]
  constructor
  · rintro (⟨hl,hn⟩ | ⟨⟨hs,hl⟩,hn⟩)
    · refine ⟨hl,Or.inl ?_⟩
      intro x hx j he
      have hh : Cut.Live (pin n (mark j)) x := fun ⟨b,hb⟩ => hl ⟨b,he.symm.trans hb⟩
      exact hn ⟨j,x,hx,hh,he⟩
    exact ⟨hl,Or.inr ⟨hs,fun x hx hs hl => hn (mem_marks.mpr ⟨_,hx,hs,hl⟩)⟩⟩
  rintro ⟨hl,hn|⟨hs,hn⟩⟩
  · left
    refine ⟨hl,?_⟩
    rintro ⟨j,x,hx,_,he⟩
    exact hn x hx j he
  right
  refine ⟨⟨hs,hl⟩,?_⟩
  intro hm
  obtain ⟨x,hx,hs,hl⟩ := mem_marks.mp hm
  exact hn x hx hs hl

theorem quiet (h : ∀ i, ¬ sees z i) : excess U z = 0 := by
  have hi : images {z} ⊆ {z ∘ pin n (blank k)} := by
    rintro _ ⟨i,x,hx,_,rfl⟩
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact not_ne_iff.mp (h i)
  have hm : marks {z} = ∅ := by
    ext a
    simp only [mem_marks,Set.mem_singleton_iff,exists_eq_left,notMem_empty,iff_false]
    exact fun hh => h _ hh.1
  have hh := single_image hi hm (U:=U)
  unfold excess toll
  omega

theorem isolated (hw : ∀ i, w i ∈ U)
    (h : ∀ j, changes (applyGate o w) j → j = i) : excess U (applyGate o w) = 0 := by
  have hc : (tasks U (applyGate o w)).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun j hj l hl => (h j (Or.inr (served.mp hj).1)).trans (h l (Or.inr (served.mp hl).1)).symm
  have hm : newMarks U (applyGate o w) false = ∅ := by
    ext j
    simp only [mem_newMarks,notMem_empty,iff_false]
    rintro ⟨⟨hj,⟨l,hl,hs⟩⟩,_⟩
    exact hl.ne ((h l (Or.inl hs)).trans (h j (Or.inl hj)).symm)
  have := volume_growth hw
  rw [hm,card_empty] at this
  unfold excess toll
  omega

theorem mixed_of_excess (hw : ∀ i, w i ∈ U) (h : 0 < excess U (applyGate o w)) :
    Mixed U (applyGate o w) := by
  constructor
  · by_contra! hn
    exact h.ne' (quiet hn)
  obtain ⟨i,hi⟩ := card_pos.mp (h.trans_le (local_bound hw))
  refine ⟨i,served.mp hi,?_⟩
  by_contra! hn
  exact h.ne' (isolated hw (i:=i) (fun j hj => by_contra fun he => hn j he hj))


end Probe

end QGCT.Gap.Tuple
