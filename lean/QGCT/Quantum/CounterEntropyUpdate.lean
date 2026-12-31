module

public import QGCT.Quantum.CounterEntropySeen

/-!
# The two internal gates of a low-bit parity update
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

variable {p : Program signature n k}
    {F P Q : BitString n → Bool}

def combine (b a c : Bool) : Bool := if b then a || c else a && c

def bond {X : Type} (b : Bool) (P Q : X → Bool) (x : X) := combine b (P x) (Q x)

lemma update (p : Program signature n (k+1)) (i : Fin n)
    (hp : ∀ x, p.eval interpretation x (Fin.last k) = P x) (b : Bool) :
    Seen (Parity.stage p i) (bond b P (fun x => x i)) P (fun x => x i) := by
  let w : Wire n (k+1) := .gate (Fin.last k)
  let l₁ := either w (.input i)
  let p₁ := p.gate l₁
  let l₂ := both (.gate (Fin.last k).castSucc) (.input i)
  cases b
  · have hl : Parents p₁ l₂ P (fun x => x i) := by
      intro a
      rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) a with rfl|rfl
      · exact .inl (fun x => (Program.eval_gate_castSucc _ _ _ _ _).trans (hp x))
      exact .inr (fun _ => rfl)
    have h := Seen.last (p:=p₁) (F:=bond false P (fun x => x i)) l₂ hl (by
      intro x
      change (p₁.eval interpretation x (Fin.last k).castSucc && x i) = (P x && x i)
      rw [show p₁ = p.gate l₁ from rfl,Program.eval_gate_castSucc,hp])
    exact (h.extend _).extend _
  have hl : Parents p l₁ P (fun x => x i) := by
    intro a
    rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) a with rfl|rfl
    · exact .inl hp
    exact .inr (fun _ => rfl)
  have h := Seen.last (p:=p) (F:=bond true P (fun x => x i)) l₁ hl (by
    intro x
    change (p.eval interpretation x (Fin.last k) || x i) = (P x || x i)
    rw [hp])
  exact ((h.extend _).extend _).extend _


end QGCT.Quantum.CounterEntropy
