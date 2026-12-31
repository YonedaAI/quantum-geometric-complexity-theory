module

public import QGCT.Quantum.PairedPanels
public import QGCT.Quantum.GroveRatio

/-!
# Delaying variation past the unblocked reader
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

structure Channels (C : Circuit signature (m*m) 1) (S : Finset (Fin (m*m))) where
  key : Fin (m*m) → Fin (m*m)
  share : Fin (m*m) → Fin C.size
  signal : Fin (m*m) → Fin C.size
  labels : S ⊆ arcInputs m
  keys : ∀ i ∈ S, key i ∈ arcInputs m
  separate : ∀ i ∈ S, key i ∉ S
  inj : Set.InjOn key ↑S
  distinct : Set.InjOn signal ↑S
  branch : ∀ i ∈ S, Reads C (key i) (share i) ∧ Binary C (share i)
  main : ∀ i ∈ S, Reads C i (signal i) ∧ Binary C (signal i)
  two : ∀ i ∈ S, ∀ g, Reads C i g → g = share i ∨ g = signal i

namespace Channels

variable (D : Channels C S)

def armed (z : BitString (m*m)) (T : Finset (Fin (m*m))) :=
  ∀ i ∈ T, z (D.key i) = bit C (D.share i)

lemma exclusive (hi : i ∈ S) : D.key i ≠ i := ne_of_mem_of_not_mem hi (D.separate i hi) |>.symm

lemma still (ht : T ⊆ S) (hx : D.armed x T)
    (hv : Varies x y T) (g : Fin C.size)
    (hg : ∀ i ∈ T, D.signal i ≠ g)
    (ha : ∀ q, Feeds C q g → traceAt C x (.gate q) = traceAt C y (.gate q)) :
    traceAt C x (.gate g) = traceAt C y (.gate g) := by
  by_contra ne
  obtain ⟨a,he⟩ := Masking.Anchors.changed_slot ne
  have hw : (C.program.lines g).wires a ∈ args C g := mem_image_of_mem _ (mem_univ _)
  cases e : (C.program.lines g).wires a with
  | gate q =>
    rw [e] at he hw
    exact he (ha q hw)
  | input i =>
    rw [e] at he hw
    have hi : i ∈ T := Classical.byContradiction fun hn => he (hv _ hn)
    obtain rfl := (D.two i (ht hi) g hw).resolve_right (hg i hi).symm
    obtain ⟨hr,hb⟩ := D.branch i (ht hi)
    have hy := (hv _ (fun he => D.separate i (ht hi) (ht he))).symm.trans (hx _ hi)
    exact ne (by rw [trace_gate,trace_gate,hb.force hr _ (hx _ hi),hb.force hr _ hy])

lemma delayed (ht : T ⊆ S) (hx : D.armed x T) (hv : Varies x y T)
    (g : Fin C.size) (hg : ∀ i ∈ T, g < D.signal i) :
    traceAt C x (.gate g) = traceAt C y (.gate g) := by
  apply D.still ht hx hv g (fun i h => (hg i h).ne.symm)
  intro q hq
  exact delayed ht hx hv q (fun i h => (before hq).trans (hg i h))
termination_by g.val
decreasing_by exact before hq

lemma equal (hi : i ∈ S) (hx : D.armed x {i}) (hv : Varies x y {i})
    (hs : traceAt C x (.gate (D.signal i)) = traceAt C y (.gate (D.signal i)))
    (g : Fin C.size) : traceAt C x (.gate g) = traceAt C y (.gate g) := by
  by_cases h : D.signal i = g
  · exact h ▸ hs
  apply D.still (singleton_subset_iff.mpr hi) hx hv g (by simpa)
  intro q hq
  exact equal hi hx hv hs q
termination_by g.val
decreasing_by exact before hq

end Channels

end QGCT.Quantum.Paired
