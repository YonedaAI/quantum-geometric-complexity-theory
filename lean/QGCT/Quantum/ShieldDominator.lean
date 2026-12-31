module

public import QGCT.Quantum.ShieldRestriction
public import QGCT.Quantum.DominatorSupport

/-!
# Any wire dominating two free inputs has nearly global support

Deleting the wire eliminates all paths from both inputs to the
output. A third free input with disjoint endpoints must reach the
wire, even when the two dominated inputs touch the prescribed block.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Components QGCT.Quantum.Scope QGCT.Quantum.Cone

namespace QGCT.Quantum.Cone.Dominator

variable {n m : ℕ} {C : Circuit signature n 1} {x y : BitString n}

def Dominates (C : Circuit signature n 1) (w : Wire n C.size) (i : Fin n) : Prop :=
  i ∉ residual C w (C.outputs 0)

lemma trace_congr (C : Circuit signature n 1) (w : Wire n C.size)
    (he : ∀ i ∈ inputs C w, x i = y i) : traceAt C x w = traceAt C y w := by
  induction w using C.program.wire_induction with
  | input i => exact he _ (by simp [inputs])
  | gate g ih =>
    by_contra h
    obtain ⟨a,ha⟩ := Masking.Anchors.changed_slot h
    exact ha (ih a fun _ hi => he _ (inputs_mono C ⟨g,a⟩ hi))

lemma trace_through (C : Circuit signature n 1) (w v : Wire n C.size)
    (hv : traceAt C x v = traceAt C y v) (he : ∀ i ∈ residual C v w, x i = y i) :
    traceAt C x w = traceAt C y w := by
  induction w using C.program.wire_induction with
  | input i =>
    by_cases h : Wire.input i = v
    · rw [h];exact hv
    exact he _ (by simp [residual,h])
  | gate g ih =>
    by_cases h : Wire.gate g = v
    · rw [h];exact hv
    by_contra hn
    obtain ⟨a,ha⟩ := Masking.Anchors.changed_slot hn
    exact ha (ih a fun _ hi => he _ (residual_mono C v ⟨g,a⟩ h hi))

variable {G : Circuit signature (m*m) 1} {w : Wire (m*m) G.size}
    {i j l : Fin (m*m)} {E T : Finset (Fin (m*m))}
    {f : BooleanFunction (m*m)} {k : ℕ}

theorem receives (hp : Shield.Panels f E k) (hc : G.Computes interpretation (single f))
    (hi : i ∈ E) (hj : j ∈ E) (hne : i ≠ j)
    (h₁ : Dominates G w i) (h₂ : Dominates G w j)
    (hl : l ∈ E) (ho : Shield.Apart i j l) : l ∈ inputs G w := by
  have ht := hp.rows i hi j hj l hl hne ho ∅ (by simp) (by simp) (by simp) (by simp)
    (fun _ => false)
  by_contra hn
  refine ht.no_compression (by simp) (by simp) (by simp) (fun x => traceAt G x w) ?_ ?_
  · intro x y hxy
    exact trace_congr G w fun p h => hxy _ (ne_of_mem_of_not_mem h hn)
  intro x y hxy _ he
  have h : traceAt G x (G.outputs 0) = traceAt G y (G.outputs 0) :=
    trace_through G _ _ he fun p h => hxy _ (ne_of_mem_of_not_mem h h₁) (ne_of_mem_of_not_mem h h₂)
  change G.eval interpretation x 0 = G.eval interpretation y 0 at h
  rwa [hc,hc,single_apply,single_apply] at h

theorem global_support (hp : Shield.Panels f E k) (hc : G.Computes interpretation (single f))
    (hi : i ∈ E) (hj : j ∈ E) (hne : i ≠ j)
    (h₁ : Dominates G w i) (h₂ : Dominates G w j) :
    (E \ inputs G w).card ≤ 8*m := by
  apply le_trans _ (Shield.near_pair i j)
  apply card_le_card
  intro l hl
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
  exact by_contra fun ho => hn (receives hp hc hi hj hne h₁ h₂ hl ho)

theorem restricted_support (hm : 2*(vertices T).card+30 ≤ m)
    {z : BitString (m*m)} (hc : G.Computes interpretation (single (Shield.problem T z)))
    (hi : i ∈ Shield.free T) (hj : j ∈ Shield.free T) (hne : i ≠ j)
    (h₁ : Dominates G w i) (h₂ : Dominates G w j) :
    (Shield.free T \ inputs G w).card ≤ 8*m :=
  global_support (Shield.restricted (k:=0) T z (by omega)) hc hi hj hne h₁ h₂

theorem hamiltonian_support (hm : 30 ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hne : i ≠ j)
    (h₁ : Dominates G w i) (h₂ : Dominates G w j) :
    (arcInputs m \ inputs G w).card ≤ 8*m := by
  have hp := Shield.restricted (m:=m) (k:=0) ∅ (fun _ => false) (by simpa [vertices])
  simpa [Shield.free,Shield.problem,mix] using
    global_support hp (G:=G) (by simpa [Shield.problem,mix]) (by simpa [Shield.free] using hi)
      (by simpa [Shield.free] using hj) hne h₁ h₂

end QGCT.Quantum.Cone.Dominator
