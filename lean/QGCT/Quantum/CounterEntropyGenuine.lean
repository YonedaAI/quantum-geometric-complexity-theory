module

public import QGCT.Quantum.CounterEntropyInfluence

/-!
# Certifying nonlinear gates in an actual program
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {P Q : (J → Bool) → Bool} {i j : J}
    {a a' : J → Bool} {b : Bool} {A B S : Finset J}

variable [Fintype J]

variable {f : BooleanFunction n} {T : Test f J} {C : Circuit signature n 1}

lemma Seen.high_gate {P Q : BitString n → Bool}
    (h : Seen C.program (bond b P Q) P Q)
    (hf : Fork (P ∘ T.row) (Q ∘ T.row) A j) (hd : 2*d < A.card) :
    ∃ g ∈ high T C d, T.signal C g = bond b (P ∘ T.row) (Q ∘ T.row) := by
  obtain ⟨g,he,hp⟩ := h
  have eg : T.signal C g = bond b (P ∘ T.row) (Q ∘ T.row) := funext fun x => he (T.row x)
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hg : Genuine T C g := by
    unfold Genuine
    rw [eg]
    refine ⟨hf.nonaffine ha b,?_⟩
    rintro u ⟨q,e,a,rfl⟩
    obtain rfl := Wire.gate.inj e
    rcases hp a with h|h
    · have hu : trace T C ((C.program.lines _).wires a) = P ∘ T.row :=
        funext fun x => h (T.row x)
      rw [hu]
      exact hf.new_left ha b
    have hu : trace T C ((C.program.lines _).wires a) = Q ∘ T.row :=
      funext fun x => h (T.row x)
    rw [hu]
    exact hf.new_right ha b
  exact ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,by rw [eg];exact hf.above b hd⟩,eg⟩


end QGCT.Quantum.CounterEntropy
