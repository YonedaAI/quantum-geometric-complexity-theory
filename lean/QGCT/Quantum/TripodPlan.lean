module

public import QGCT.Quantum.PromisedCharge

/-!
# Simultaneous removal of gates whose consumers are also resolved

An arbitrary collection of local assignments is allowed. A gate may be discarded on its assignment when every immediate consumer resolves on a subset of the same pins and uses no discarded alias. The expanded circuit remains correct on the full cube.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Promised
open QGCT.Quantum.Promised.Plan

variable {n m k : ℕ} {C : Circuit signature n 1} {H B : Finset (Fin C.size)}
  {z x : BitString n} {T : Finset (Fin n)} {g h : Fin C.size}
  {Q : Fin C.size → Finset (Fin n)}

open scoped Classical

def Quiet (C : Circuit signature n 1) (B : Finset (Fin C.size))
    (w : Wire n C.size) := ∀ g ∈ B, w ≠ .gate g

def Rule (C : Circuit signature n 1) (B : Finset (Fin C.size))
    (z : BitString n) (S : Finset (Fin n)) (g : Fin C.size) :=
  (∃ b, ∀ x, Scope.Fixed x z S → traceAt C x (.gate g) = b) ∨
    ∃ w : Wire n C.size, w.rank ≤ g.val ∧ Quiet C B w ∧
      ∀ x, Scope.Fixed x z S → traceAt C x (.gate g) = traceAt C x w

/-- The sites in H remain. Those in B may be discarded as soon as
their local pins hold, since all their immediate users then simplify
independently of the value present at a discarded site. -/
structure Schedule (C : Circuit signature n 1) (H B : Finset (Fin C.size))
    (z : BitString n) (T : Finset (Fin n)) where
  pins : Fin C.size → Finset (Fin n)
  sub : ∀ g, pins g ⊆ T
  small : ∀ g, (pins g).card ≤ 6
  out : Quiet C B (C.outputs 0)
  marked : ∀ g ∈ B, g ∉ H
  stops : ∀ g ∈ B, ∀ h, Feeds C g h → h ∉ H ∧ pins h ⊆ pins g
  simple : ∀ g ∉ H, g ∉ B → Rule C B z (pins g) g

namespace Schedule

variable (S : Schedule C H B z T) (D : Plan C H z T)

def Agree :=
  D.pins = S.pins ∧ ∀ g ∉ H, g ∉ B →
    (∀ x, Scope.Fixed x z (D.pins g) →
      traceAt C x (.gate g) = targetValue (traceAt C x) (D.target g)) ∧
    (∀ w, D.target g = .inr w → Quiet C B w)

theorem compile (i : Fin n) : ∃ D : Plan C H z T, S.Agree D := by
  have hx (g : Fin C.size) : ∃ t : Target n C.size,
      (∀ w, t = .inr w → w.rank ≤ g.val) ∧
        (g ∉ H → g ∉ B →
          (∀ x, Scope.Fixed x z (S.pins g) → traceAt C x (.gate g) =
            targetValue (traceAt C x) t) ∧ (∀ w, t = .inr w → Quiet C B w)) := by
    by_cases e : g ∈ H ∨ g ∈ B
    · exact ⟨.inl false,by simp,fun hn hb => (e.elim hn hb).elim⟩
    obtain ⟨hn,hb⟩ := not_or.mp e
    rcases S.simple g hn hb with ⟨b,h⟩|⟨w,hw,hq,h⟩
    · exact ⟨.inl b,by simp,fun _ _ => ⟨h,by simp⟩⟩
    exact ⟨.inr w,fun _ e => Sum.inr.inj e ▸ hw,
      fun _ _ => ⟨h,fun _ e => Sum.inr.inj e ▸ hq⟩⟩
  choose t ht he using hx
  exact ⟨⟨i,S.pins,S.sub,S.small,t,ht⟩,rfl,he⟩

theorem correct (ha : S.Agree D) (x : BitString n) (w : Wire n C.size)
    (hw : ∀ g ∈ B, Scope.Fixed x z (D.pins g) → w ≠ .gate g) :
    D.value x (transfer w) = traceAt C x w := by
  induction w using WellFounded.induction (measure Wire.rank).wf with
  | h w ih =>
    cases w with
    | input _ => rfl
    | gate g =>
      rw [transfer]
      by_cases e : g ∉ H ∧ Scope.Fixed x z (D.pins g)
      · have hs := ha.2 g e.1 (fun h => hw g h e.2 rfl)
        rw [D.active e.2 e.1,hs.1 x e.2]
        cases ht : D.target g with
        | inl _ => rfl
        | inr w =>
          exact ih _ (Nat.lt_succ_of_le (D.legal g w ht)) (fun d hd _ => hs.2 _ ht d hd)
      have hr (a) : D.value x (transfer ((C.program.lines g).wires a)) =
          traceAt C x ((C.program.lines g).wires a) := by
        refine ih _ (Nat.lt_succ_of_le (Surplus.legal C g a)) ?_
        intro d hd hh he
        obtain ⟨nh,hs⟩ := S.stops d hd g (mem_image.mpr ⟨a,mem_univ _,he⟩)
        rw [← ha.1] at hs
        exact e ⟨nh,fun i hi => hh i (hs hi)⟩
      by_cases hg : g ∈ H
      · rw [value_block,trace_gate]
        change Surplus.read (last H g) _ = _
        rw [last,ite_eq_left hg]
        exact congrArg (interpretation (C.program.lines g).op) (funext hr)
      have hn : D.value x (ref g 10) = false :=
        Bool.eq_false_iff.mpr (fun h => e ⟨hg,(D.on_iff _ _).mp h⟩)
      rw [D.last_value _ hg,D.retained,D.substitute,D.actual,D.complement,hn,trace_gate]
      simp only [Bool.not_false,Bool.true_and,Bool.false_and,Bool.or_false]
      exact congrArg (interpretation (C.program.lines g).op) (funext hr)

theorem agrees (ha : S.Agree D) {f : BooleanFunction n}
    (hc : C.Computes interpretation (single f)) : D.result = f := by
  funext x
  exact (S.correct D ha x _ (fun g h _ => S.out g h)).trans (congrFun (hc x) 0)

end Schedule

end QGCT.Quantum.Tripod
