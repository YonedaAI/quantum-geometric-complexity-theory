module

public import QGCT.Quantum.UniversalLive

/-!
# An injective preservation of gate values and their immediate operand traces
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

open QGCT.Quantum.Nonlinear

variable {D : Circuit signature n 1} {J : Type} {f : BooleanFunction n} {T : Test f J}

structure Tracks (p : Program signature n k) (q : Program signature n l)
    (e : Fin k ↪ Fin l) : Prop where
  eval : ∀ g x, q.eval interpretation x (e g) = p.eval interpretation x g
  ports : ∀ g a, ∃ b, ∀ x,
    q.trace interpretation x ((q.lines (e g)).wires a) =
      p.trace interpretation x ((p.lines g).wires b)

lemma Extends.tracks (h : Extends p q) : ∃ e, Tracks p q e := by
  induction h with
  | refl => exact ⟨Function.Embedding.refl _,fun _ _ => rfl,fun _ a => ⟨a,fun _ => rfl⟩⟩
  | @step l q _ line ih =>
    obtain ⟨e,he⟩ := ih
    let d : Fin k ↪ Fin (l+1) :=
      ⟨fun i => (e i).castSucc,fun _ _ h => e.injective (Fin.castSucc_injective _ h)⟩
    refine ⟨d,fun g x => (Program.eval_gate_castSucc _ _ _ _ _).trans (he.eval g x),?_⟩
    intro g
    change ∀ a, ∃ b, ∀ x,
      (q.gate line).trace interpretation x (((q.gate line).lines (e g).castSucc).wires a) =
        p.trace interpretation x ((p.lines g).wires b)
    rw [Program.lines_gate_castSucc]
    intro a
    obtain ⟨b,hb⟩ := he.ports g a
    exact ⟨b,fun x => (Program.trace_gate_castSucc _ _ _ _ _).trans (hb x)⟩

variable {e : Fin C.size ↪ Fin D.size}

lemma Tracks.signal (h : Tracks C.program D.program e) (T : Test f J) (g) :
    T.signal D (e g) = T.signal C g := funext fun x => h.eval g (T.row x)

lemma Tracks.genuine (h : Tracks C.program D.program e) {g : Fin C.size}
    (hg : Genuine T C g) : Genuine T D (e g) := by
  unfold Genuine
  rw [h.signal]
  refine ⟨hg.1,?_⟩
  rintro u ⟨i,hg',a,rfl⟩
  have hi := Wire.gate.inj hg'
  subst i
  obtain ⟨b,hb⟩ := h.ports g a
  have eq : trace T D ((D.program.lines (e g)).wires a) =
      trace T C ((C.program.lines g).wires b) := funext fun x => hb (T.row x)
  rw [eq]
  exact hg.2 _ ⟨g,rfl,b,rfl⟩

lemma Tracks.high [Fintype J] (h : Tracks C.program D.program e) {g : Fin C.size}
    (hg : g ∈ high T C d) : e g ∈ high T D d := by
  obtain ⟨he,hv⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.genuine (mem_filter.mp he).2⟩,?_⟩
  rwa [h.signal]


end QGCT.Quantum.Universal
