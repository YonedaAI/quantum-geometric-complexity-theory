module

public import QGCT.Quantum.TripodPointer

/-!
# Local savings with mixed choices of the pins

The local record includes all readers of every assigned label. Disjoint payments therefore impose compatible values without a separate matching on the inputs.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}

variable (ht : 2*(k+1)^t+2 < m)

variable {z' : BitString (m*m)} {X : Finset (Fin (m*m))} {c : Bool}

def Preset (C : Circuit signature (m*m) 1) (z : BitString (m*m)) (X : Finset (Fin (m*m)))
    (w : Wire (m*m) C.size) (b : Bool) :=
  ∀ x, Scope.Fixed x z X → traceAt C x w = b

def Redundant (C : Circuit signature (m*m) 1) (z : BitString (m*m)) (X : Finset (Fin (m*m)))
    (g : Fin C.size) :=
  ∃ w ∈ args C g, ∃ c, Preset C z X w c

lemma Preset.saved (e : Preset C z' X w c) (h : w ∈ args C g) : Redundant C z' X g :=
  ⟨w,h,c,e⟩

lemma preset_input (C : Circuit signature (m*m) 1) (hi : i ∈ X) (he : z' i = c) :
    Preset C z' X (.input i) c := fun _ h => (h _ hi).trans he

lemma Preset.force (e : Preset C z' X w (bit C g)) (hg : Binary C g)
    (h : w ∈ args C g) : Preset C z' X (.gate g) (bit C g) := by
  intro x hx
  rw [trace_gate,hg.force h _ (e x hx)]

lemma Preset.pair {v : Wire (m*m) C.size} {b : Bool} (e : Preset C z' X w c)
    (e' : Preset C z' X v b) (hp : Pair C g w v) :
    Preset C z' X (.gate g) (logic (bit C g) c b) := by
  intro x hx
  rw [hp.eval,e _ hx,e' _ hx]

lemma Redundant.bypass (hg : Binary C g) (h : Redundant C z' X g)
    (hn : ∀ d ∈ B, ¬ Feeds C d g) : Bypass C B z' X g := by
  obtain ⟨w,hw,c,he⟩ := h
  by_cases eq : c = bit C g
  · subst c
    exact Or.inl ⟨_,he.force hg hw⟩
  obtain ⟨v,hv⟩ := hg.pair hw
  have hc : c = !bit C g := by cases c <;> cases h : bit C g <;> simp_all
  refine Or.inr ⟨v,hv.right,?_,?_⟩
  · intro d hd e
    subst v
    exact hn _ hd hv.right
  intro x hx
  rw [hv.eval,he x hx,hc,logic_pass]

/-- Each payment uses at most four labels and thirteen distinct gates.
The claim condition controls overlap with other potential payments. -/
structure Payment (A : Finset (Gain C (arcInputs m))) (k t : ℕ) where
  root : Fin C.size
  labels : Finset (Fin (m*m))
  bits : BitString (m*m)
  gates : Finset (Fin C.size)
  dead : Finset (Fin C.size)
  bound : labels.card ≤ 4
  count : gates.card = 3*labels.card+1
  free : ∀ i ∈ labels, i ∉ used A
  seen : ∀ i ∈ labels, ∃ g, Reads C i g
  all : ∀ i ∈ labels, ∀ g, Reads C i g → g ∈ gates
  valid : ∀ g ∈ gates, OpenGate A g
  claimed : ∀ g ∈ gates, Claim A k t root g
  sub : dead ⊆ gates
  sealed : ∀ g ∈ dead, ∀ h, Feeds C g h →
    h ∈ gates ∧ ∃ b, Preset C bits labels (.gate h) b
  saved : ∀ g ∈ gates, g ∉ dead → Redundant C bits labels g

namespace Payment

variable (p : Payment A k t)

lemma small : p.gates.card ≤ 13 := by
  rw [p.count]
  have := p.bound
  omega

lemma disjoint {q : Payment A k t} (h : Disjoint p.gates q.gates) :
    Disjoint p.labels q.labels := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨g,e⟩ := p.seen i hi
  exact disjoint_left.mp h (p.all i hi g e) (q.all i hj g e)

end Payment

end QGCT.Quantum.Tripod
