module

public import QGCT.Quantum.PairedDelay

/-!
# Exact transmission under a local control bit and two endpoint flags
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Localize QGCT.Quantum.Frontier
open QGCT.Quantum.Tripod (Preset Redundant)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size} {i j : Fin (m*m)}
    {T S W L : Finset (Fin (m*m))} {H : Finset (Fin C.size)}
    {x y z : BitString (m*m)} {M : Assignment A}

open scoped Classical

namespace Channels

variable (D : Channels C S)

lemma forced (hi : i ∈ S) (he : x i = bit C (D.signal i)) :
    traceAt C x (.gate (D.signal i)) = bit C (D.signal i) := by
  obtain ⟨hr,hb⟩ := D.main i hi
  rw [trace_gate,hb.force hr _ he]

lemma pivotal (hi : i ∈ S)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : C.outputs 0 = .gate g)
    (hx : D.armed x {i}) (hv : Varies x y {i})
    (hf : directedHamiltonian m x ≠ directedHamiltonian m y) :
    traceAt C x (.gate (D.signal i)) = x i := by
  have he : traceAt C x (.gate (D.signal i)) ≠ traceAt C y (.gate (D.signal i)) := by
    intro e
    have ht := D.equal hi hx hv e g
    rw [← ho] at ht
    change C.eval interpretation x 0 = C.eval interpretation y 0 at ht
    rw [hc,hc,single_apply,single_apply] at ht
    exact hf ht
  by_cases h : x i = bit C (D.signal i)
  · exact (D.forced hi h).trans h.symm
  have hne : x i ≠ y i := by
    intro hn
    exact hf (congrArg _ (show x = y from funext fun j => by
      by_cases e : j = i
      · exact e.symm ▸ hn
      exact hv _ (by simpa)))
  have hy : y i = bit C (D.signal i) := by
    cases e : x i <;> cases f : y i <;> cases u : bit C (D.signal i) <;> grind
  rw [D.forced hi hy] at he
  cases e : x i <;> cases f : traceAt C x (.gate (D.signal i)) <;>
    cases u : bit C (D.signal i) <;> grind

theorem transmit (hi : i ∈ S)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ho : C.outputs 0 = .gate g) (hz : D.armed z S) (hl : L ⊆ S)
    (ht : ∀ j ∈ L, D.signal i < D.signal j) (hp : Enabled L D.key z x)
    (hx : Scope.Fixed x z (insert (D.key i) (Beacon.flags i))) :
    traceAt C x (.gate (D.signal i)) = x i := by
  obtain ⟨T,hT,hk,hp⟩ := hp
  obtain ⟨y,v,hxy,hyv,hf⟩ := hp i (D.labels hi) (fun _ h => hx _ (mem_insert_of_mem h))
  have hS := hT.trans hl
  have ha : D.armed x T := fun l h => (hk l h).trans (hz _ (hS h))
  have he := D.delayed hS ha hxy (D.signal i) (fun j h => ht j (hT h))
  have hy : D.armed y {i} := by
    intro j h
    obtain rfl := mem_singleton.mp h
    exact (hxy _ (fun hn => D.separate j hi (hS hn))).symm.trans
      ((hx _ (mem_insert_self _ _)).trans (hz _ hi))
  exact he.trans ((D.pivotal hi hc ho hy hyv hf).trans
    (hxy i (fun h => (ht _ (hT h)).false)).symm)

end Channels

end QGCT.Quantum.Paired
