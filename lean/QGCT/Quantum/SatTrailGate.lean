module

public import QGCT.Quantum.SatTrailCount

/-!
# Conditional formula subadditivity at an actual circuit gate
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

def residualSize (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (P : Finset (Pins C)) (x : BitString n) (w : Pins C) :=
  if w ∈ P then 0 else localSize C e A P x w

lemma residual_input (hp : Projection e) (i : Fin L) :
    residualSize C e A P x (.input i) ≤ inputCost e i := by
  unfold residualSize
  split
  · exact Nat.zero_le _
  exact least_input hp i _

lemma earlier (hp : Projection e) (h : u.rank < w.rank) :
    least C e u (history C e A P w x) ≤ residualSize C e A P x u := by
  unfold residualSize
  split
  · rename_i hu
    exact (least_zero ⟨observe C e u x,
      fun _ hy => ((mem_filter.mp hy).2 _ hu h).symm⟩).le
  refine least_mono hp _ fun y hy => ?_
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,fun v hv hr => he _ hv (hr.trans h)⟩

lemma output_le (hp : Projection e) :
    outputSize C e A P x ≤ residualSize C e A P x (C.outputs 0) := by
  unfold residualSize outputSize
  split
  · rename_i hu
    exact (least_zero ⟨observe C e _ x,
      fun _ hy => ((mem_filter.mp hy).2 _ hu).symm⟩).le
  refine least_mono hp _ fun y hy => ?_
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,fun v hv _ => he _ hv⟩

lemma gate_le (hp : Projection e) (A : Finset (BitString n)) (P : Finset (Pins C))
    (x : BitString n) (g : Fin C.size) :
    localSize C e A P x (.gate g) ≤
      ∑ i, residualSize C e A P x ((C.program.lines g).wires i) := by
  let V := history C e A P (.gate g) x
  have hm (i) : ∃ F : Formula signature n,
      F.leafSize ≤ residualSize C e A P x ((C.program.lines g).wires i) ∧
      ∀ y ∈ V, F.eval interpretation y = observe C e ((C.program.lines g).wires i) y := by
    obtain ⟨F,hF,he⟩ := fits (C:=C) hp ((C.program.lines g).wires i) V
    exact ⟨F,hF.trans (earlier hp (C.program.rank_lt_of_lines_eq _ rfl i)),he⟩
  choose F hF he using hm
  refine Nat.sInf_le (s:=options C e (.gate g) V) ⟨.gate (C.program.lines g).op F,?_,?_⟩
  · rw [Formula.leafSize_gate]
    exact sum_le_sum fun _ _ => hF _
  intro y hy
  rw [Formula.eval_gate,observe,C.program.trace_gate]
  exact congrArg _ (funext fun a => he a _ hy)

lemma selected_cost (hi : ∀ i, Wire.input i ∉ P)
    (f : Pins C → ℕ) :
    ∑ w ∈ P, f w = ∑ g, if Wire.gate g ∈ P then f (.gate g) else 0 := by
  let g := fun w => if w ∈ P then f w else 0
  have he : ∑ w ∈ P, f w = ∑ w, g w := by
    rw [show (∑ w, g w) = ∑ w ∈ univ.filter (· ∈ P), f w from (sum_filter _ _).symm]
    simp
  rw [he,← Equiv.sum_comp (Wire.equiv L C.size).symm,Fintype.sum_sum_type]
  change (∑ i, g (.input i)) + (∑ j, g (.gate j)) = _
  simp [g,hi]


end QGCT.Quantum.SatTrail
