module

public import QGCT.Gap.Incidence

/-!
# Live signals and single-source changes

A signal is live at a vertex when it is true on the corresponding
singleton row. Every live signal is reached from that input via live
signals. Before the first fork, an additional live vertex forces
inclusion of neighborhoods in the graph of accepted pairs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Finset

abbrev Network := Net I₇ positiveGate

def Live (i : Vertex) (f : Bit) := f (unit i) = true

def Falls (s t : Row) (f : Bit) := f s = true ∧ f t = false

variable {P : Network} {x y z : Bit} {i j : Vertex} {s t : Row}

theorem input_vertex (i : Vertex) : input i ∈ I₇ := (mem_seven _).mpr ⟨i,rfl⟩

theorem input_live (i : Vertex) : Live i (input i) := by simp [Live,input,unit]

theorem output_not_live (i : Vertex) : ¬ Live i seven := by simp [Live,seven_unit]

theorem live_parent (h : positiveGate z x y) (hz : Live i z) : Live i x ∨ Live i y := by
  rcases h with rfl | rfl
  · exact Or.inl (Bool.and_eq_true_iff.mp hz).1
  · exact Bool.or_eq_true_iff.mp hz

theorem fall_parent (h : positiveGate z x y) (hz : Falls s t z) :
    Falls s t x ∨ Falls s t y := by
  rcases h with rfl | rfl <;>
    simp only [Falls, meetBit, joinBit] at * <;>
    cases hxs : x s <;> cases hxt : x t <;> cases hys : y s <;> cases hyt : y t <;>
      simp_all

theorem live_origin (P : Network) (i : Vertex) : P.Origin (input i) (Live i) := by
  constructor
  · intro w hw he
    obtain ⟨j,rfl⟩ := (mem_seven _).mp hw
    exact congrArg input (by simpa [Live,input,unit] using he)
  · intro w hw he
    obtain ⟨x,y,_,ha,hg⟩ := P.valid _ hw
    rcases live_parent hg he with h | h
    · exact ⟨x,by simp [ha],h⟩
    · exact ⟨y,by simp [ha],h⟩

theorem fall_origin (P : Network) (i : Vertex)
    (h : ∀ j, s j = true → t j = false → j = i) : P.Origin (input i) (Falls s t) := by
  constructor
  · intro w hw he
    obtain ⟨j,rfl⟩ := (mem_seven _).mp hw
    exact congrArg input (h j he.1 he.2)
  · intro w hw he
    obtain ⟨x,y,_,ha,hg⟩ := P.valid _ hw
    rcases fall_parent hg he with h | h
    · exact ⟨x,by simp [ha],h⟩
    · exact ⟨y,by simp [ha],h⟩

theorem edge_origin (P : Network) (i j : Vertex) :
    P.Origin (input i) (Falls (pair i j) (unit j)) := by
  apply fall_origin
  intro k hs ht
  simp only [pair,unit,decide_eq_true_iff,decide_eq_false_iff_not] at hs ht
  exact hs.resolve_right ht

theorem edge_falls (h : Edge i j) : Falls (pair i j) (unit j) seven :=
  ⟨h,seven_unit j⟩

theorem uses_all (ht : P.Trimmed seven) : P.Used seven := by
  refine ⟨ht, fun u hu => ?_⟩
  obtain ⟨i,rfl⟩ := (mem_seven _).mp hu
  obtain ⟨j,hj,_⟩ := escaping_neighbor 0 i
  exact (edge_origin P i j).used ((P.mem_all.mp ht.output).resolve_left seven_not_input)
    (edge_falls hj)

theorem live_pair (hx : x ∈ P.all) (h : Live i x) (j : Vertex) : x (pair i j) = true := by
  have ha : P.Origin (input i) (Falls (unit i) (pair i j)) := by
    apply fall_origin
    intro k hk _
    simpa [unit] using hk
  by_contra! hn
  have hu := ((Net.Corridor.beginAt P (input_vertex i)).forces ha hx
    (show Falls _ _ x from ⟨h, by simpa using hn⟩) (by simp [Net.Corridor.beginAt])).1
  have hl := hu.2
  simp [input,pair] at hl

theorem corridor_dominates (ht : P.Trimmed seven) (c : P.Corridor (input i) x)
    (hj : Live j x) : Dominates i j := by
  intro k hk
  by_contra hn
  have ha : P.Origin (input i) (Falls (pair i k) (pair j k)) := by
    apply fall_origin
    intro l hs hv
    simp only [pair,decide_eq_true_iff,decide_eq_false_iff_not] at hs hv
    exact hs.resolve_right (fun h => hv (Or.inr h))
  have hu := c.root ht ha ⟨hk, by simpa [Edge] using hn⟩
  exact Bool.noConfusion ((live_pair c.endpoint hj k).symm.trans hu.2)

end QGCT.Gap
