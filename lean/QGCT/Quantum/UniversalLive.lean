module

public import QGCT.Quantum.UniversalCover

/-!
# A universally crossing realization with every gate reaching its output
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

open QGCT.Quantum.Echo

variable {C : Circuit signature n 1} {x y : BitString n}
    {A : Finset (Site C)} {a b : Site C}

def Edge (C : Circuit signature n 1) (i j : Fin C.size) :=
  ∃ a, (C.program.lines j).wires a = .gate i

/-- Every gate has a path to the designated output. This is a syntactic
condition and does not assert semantic minimality. -/
def Live (C : Circuit signature n 1) :=
  ∀ i : Fin C.size, ∃ j, Relation.ReflTransGen (Edge C) i j ∧ Wire.gate j = C.outputs 0

theorem live_of_covered (h : Covered C.program (C.outputs 0) 0) : Live C := by
  intro i
  suffices hh : ∀ t : ℕ, ∀ i : Fin C.size, C.size-i.val ≤ t →
      ∃ j, Relation.ReflTransGen (Edge C) i j ∧ Wire.gate j = C.outputs 0 from
    hh _ i le_rfl
  intro t
  induction t with
  | zero => intro i hi;omega
  | succ t ih =>
    intro i hi
    rcases h i (Nat.zero_le _) with e|⟨j,a,e⟩
    · exact ⟨i,.refl,e⟩
    have hj := C.program.rank_lt_of_lines_eq j rfl a
    rw [e] at hj
    have hij : i.val < j.val := Nat.lt_of_succ_lt_succ hj
    obtain ⟨g,hg,he⟩ := ih j (by omega)
    exact ⟨g,hg.head ⟨a,e⟩,he⟩

theorem finish (C : Circuit signature n 1) :
    ∃ D : Circuit signature n 1, Extends C.program D.program ∧ D.size ≤ 3*C.size ∧
      Equivalent C D ∧ Live D := by
  obtain ⟨l,q,v,e,hl,hq,he⟩ := cover C.program (C.outputs 0) C.size le_rfl (fun _ hi => by omega)
  exact ⟨⟨q,fun _ => v⟩,e,show l ≤ 3*C.size by omega,he,live_of_covered hq⟩

theorem live_preserve [NeZero n] (C : Circuit signature n 1) :
    ∃ D : Circuit signature n 1, Extends C.program D.program ∧
      D.size ≤ 3*(C.size+rate*n) ∧ Equivalent C D ∧ Live D ∧
      Overlap D.program ∧ UniversalCrossing D := by
  obtain ⟨D,e,hd,h,ho,_⟩ := preserve C
  obtain ⟨E,f,he,g,hl⟩ := finish D
  have hm := f.overlap ho
  exact ⟨E,e.trans f,he.trans (Nat.mul_le_mul_left _ hd),h.trans g,hl,hm,hm.crossing⟩


end QGCT.Quantum.Universal
