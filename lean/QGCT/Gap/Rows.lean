module

public import QGCT.Gap.Robust

/-!
# Input rows for the six-cycle and its seven-variable extension

The finite checks in this file concern only the incidence patterns of
seven labelled vertices and explicitly given Boolean input rows. No
circuit enumeration is needed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Finset

abbrev Vertex := Fin 7

def zero : Row := fun _ => false

def unit (i : Vertex) : Row := fun j => decide (j = i)

def pair (i j : Vertex) : Row := fun k => decide (k = i ∨ k = j)

def reset (s : Row) : Row := fun i => if i = 6 then false else s i

def zeroBit : Bit := fun _ => false

def six : Bit := seven ∘ reset

def I₆ : Vertices := (univ.erase (6 : Vertex)).image input

def I₇ : Vertices := univ.image input

theorem input_injective : Function.Injective input := by
  intro i j h
  have he := congrFun h (unit i)
  simpa [input,unit,eq_comm] using he

theorem mem_six (v : Bit) : v ∈ I₆ ↔ ∃ i : Vertex, i ≠ 6 ∧ input i = v := by
  simp [I₆]

theorem mem_seven (v : Bit) : v ∈ I₇ ↔ ∃ i : Vertex, input i = v := by
  simp [I₇]

@[simp] theorem card_six : I₆.card = 6 := by
  rw [I₆, card_image_of_injective _ input_injective]
  simp

@[simp] theorem card_seven : I₇.card = 7 := by
  rw [I₇, card_image_of_injective _ input_injective]
  simp

theorem six_unit : ∀ i, six (unit i) = false := by decide
theorem seven_unit : ∀ i, seven (unit i) = false := by decide
theorem six_zero : six zero = false := rfl
theorem seven_zero : seven zero = false := rfl

theorem six_nonzero : six ≠ zeroBit := by
  intro h
  have hu := congrFun h (pair 0 4)
  exact Bool.noConfusion (show true = false from hu)

theorem six_not_input : six ∉ I₆ := by
  intro h
  obtain ⟨i,_,hi⟩ := (mem_six _).mp h
  have he := six_unit i
  rw [← hi] at he
  simp [unit,input] at he

theorem seven_not_input : seven ∉ I₇ := by
  intro h
  obtain ⟨i,hi⟩ := (mem_seven _).mp h
  have he := seven_unit i
  rw [← hi] at he
  simp [unit,input] at he

def testRow (i j k : Vertex) (b t : Bool) : Row :=
  fun v => if v = i then t else if v = j then b else decide (v = k)

set_option maxRecDepth 4096 in
theorem six_tests :
    ∀ i j : Vertex, i ≠ 6 → j ≠ 6 → i ≠ j → ∀ b : Bool, ∃ k : Vertex,
      six (testRow i j k b true) ≠ six (testRow i j k b false) := by
  decide

theorem six_robust : Robust I₆ six := by
  intro u hu v hv hne b
  obtain ⟨i,hi,rfl⟩ := (mem_six _).mp hu
  obtain ⟨j,hj,rfl⟩ := (mem_six _).mp hv
  have hij : i ≠ j := fun h => hne (congrArg input h)
  obtain ⟨k,hk⟩ := six_tests i j hi hj hij b
  refine ⟨_, _, ⟨hk, ?_⟩, by simp [input,testRow,hij.symm], by simp [input,testRow,hij.symm]⟩
  intro w hw hm
  obtain ⟨l,_,rfl⟩ := (mem_six _).mp hw
  by_cases hl : l = i
  · exact congrArg input hl
  exact (hm (by simp [input,testRow,hl])).elim

theorem six_essential : Essential I₆ six := by
  intro u hu
  obtain ⟨v,hv,hn⟩ := exists_mem_ne (s := I₆) (by simp) u
  obtain ⟨s,t,he,_⟩ := six_robust u hu v hv hn.symm false
  exact ⟨s,t,he⟩

theorem six_net_lower (P : Net I₆ signed) (h : six ∈ P.all) : 8 ≤ P.gates.card := by
  obtain ⟨Q,hq,hu⟩ := P.trim h
  have hr := (Q.mem_all.mp hq.output).resolve_left six_not_input
  exact (six_robust.six card_six (six_essential.used hq hr) hr).trans hu

end QGCT.Gap
