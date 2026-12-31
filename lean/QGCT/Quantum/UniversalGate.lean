module

public import QGCT.Quantum.UniversalProgram

/-!
# A four-gate exclusive-or on available signals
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

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

open QGCT.Quantum.Parity

def plus (a b : Signal n) : Signal n := fun x => a x ^^ b x

lemma constant (p : Program signature n k) :
    ∃ q : Program signature n (k+1), Extends p q ∧ Available q (fun _ => false) := by
  let line : Line signature n k := ⟨.const false,fun i => i.elim0⟩
  exact ⟨p.gate line,.step .refl _,.intro (.gate (Fin.last k)) (fun x =>
    Program.eval_gate_last _ _ _ _)⟩

lemma add_gate (ha : Available p a) (hb : Available p b) :
    ∃ q : Program signature n (k+4), Extends p q ∧ Available q (plus a b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  let p₁ := p.gate (either u v)
  let p₂ := p₁.gate (both u.castSucc v.castSucc)
  let p₃ := p₂.gate (negate (.gate (Fin.last (k+1))))
  let q := p₃.gate (both (.gate (Fin.last k).castSucc.castSucc) (.gate (Fin.last (k+2))))
  refine ⟨q,.step (.step (.step (.step .refl _) _) _) _,.intro (.gate (Fin.last (k+3))) ?_⟩
  intro x
  have h₁ : p₁.eval interpretation x (Fin.last k) = (a x || b x) := by
    unfold p₁
    rw [Program.eval_gate_last]
    change (p.trace interpretation x u || p.trace interpretation x v) = _
    rw [hu,hv]
  have h₂ : p₂.eval interpretation x (Fin.last (k+1)) = (a x && b x) := by
    unfold p₂
    rw [Program.eval_gate_last]
    change (p₁.trace interpretation x u.castSucc && p₁.trace interpretation x v.castSucc) = _
    unfold p₁
    rw [Program.trace_gate_castSucc,Program.trace_gate_castSucc,hu,hv]
  change q.eval interpretation x (Fin.last (k+3)) = _
  unfold q
  rw [Program.eval_gate_last]
  change (p₃.eval interpretation x (Fin.last k).castSucc.castSucc &&
    p₃.eval interpretation x (Fin.last (k+2))) = _
  unfold p₃
  rw [Program.eval_gate_castSucc,Program.eval_gate_last]
  have h₃ : p₂.eval interpretation x (Fin.last k).castSucc = (a x || b x) :=
    (Program.eval_gate_castSucc _ _ _ _ _).trans h₁
  change (p₂.eval interpretation x (Fin.last k).castSucc &&
    !(p₂.eval interpretation x (Fin.last (k+1)))) = _
  rw [h₂,h₃,plus]
  cases a x <;> cases b x <;> rfl


end QGCT.Quantum.Universal
