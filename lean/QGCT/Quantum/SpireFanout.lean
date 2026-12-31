module

public import QGCT.Quantum.SpireColor

/-!
# Three forced users supply three additional payments
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)}

open scoped Classical

lemma Regular.independent (a : D.Regular k P X Y) : D.independent k X Y :=
  fun h₁ h₂ h₃ h₄ => a.unique a.test h₁ h₂ h₃ h₄

lemma marked_front (h : T ⊆ D.doubles k X Y) : D.marks T ⊆ D.frontline k X Y := by
  intro g hg
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
  exact mem_biUnion.mpr ⟨i,h hi,he⟩

lemma Regular.marked_paid (a : D.Regular k P X Y) (h : T ⊆ D.doubles k X Y) (b : Bool) :
    D.marks T ⊆ D.paid P Y T b := by
  intro g hg
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
  exact a.direct (safe_reader (mem_sdiff.mp (h hi)).1 he).clear he hi b

/-- Count downstream payments outside the raw readers of T. -/
def downstream (D : Frame C A π) (P : ℕ) (Y : Finset (Fin C.size))
    (T : Finset (Fin n)) (b : Bool) (u : Fin C.size) :=
  (D.paid P Y T b).filter fun g => u < g ∧ g ∉ D.marks T

structure Driven (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool) (u : Fin C.size) : Prop
    extends D.Regular k P X Y where
  targets : T ⊆ D.doubles k X Y
  enters : D.exits u ⊆ D.marks T
  forcing : ∀ g ∈ D.exits u, D.FixedAt P T b 1 (.gate g) b

namespace Driven

variable (a : D.Driven k P X Y T b u)

include a

lemma front (hg : g ∈ D.exits u) : g ∈ D.frontline k X Y :=
  marked_front a.targets (a.enters hg)

lemma safe (hg : g ∈ D.exits u) : D.Safe Y 5 g := by
  obtain ⟨i,hi,hr⟩ := Frame.front (a.front hg)
  exact safe_reader hi hr.choose_spec.first

lemma leaves (hg : g ∈ D.exits u) (hq : q ∈ D.exits g) :
    q ∈ D.downstream P Y T b u := by
  have hr := a.external (a.front hg) hq
  exact mem_filter.mpr ⟨a.earn ((a.safe hg).step hq).clear hq (a.forcing _ hg) (by decide),
    (exit_lt hg).trans (exit_lt hq),fun h => (mem_sdiff.mp hr).2 (marked_front a.targets h)⟩

lemma continues (hp : D.Safe Y 2 h) (hu : u < h)
    (hf : D.FixedAt P T b 5 (.gate h) b) :
    ∃ w ∈ D.downstream P Y T b u, h < w := by
  obtain ⟨w,hw⟩ := a.exit hp.clear
  have hs := hp.step hw
  by_cases hn : w ∈ D.marks T
  · obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hn
    obtain ⟨c,hc⟩ := a.two hs.clear.mass hw hr (by simp)
    have hfx := hc.constant a.toRules hf (D.raw P b hi)
    obtain ⟨v,hv⟩ := a.exit hs.clear
    have he := (exit_lt hw).trans (exit_lt hv)
    have hu' := a.external (marked_front a.targets hn) hv
    exact ⟨v,mem_filter.mpr ⟨a.earn (hs.step hv).clear hv hfx (by decide),hu.trans he,
      fun h => (mem_sdiff.mp hu').2 (marked_front a.targets h)⟩,he⟩
  exact ⟨w,mem_filter.mpr ⟨a.earn hs.clear hw hf (by decide),hu.trans (exit_lt hw),hn⟩,
    exit_lt hw⟩

end Driven

end QGCT.Quantum.Residual.Frame
