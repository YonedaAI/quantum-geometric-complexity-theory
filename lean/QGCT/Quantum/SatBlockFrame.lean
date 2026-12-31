module

public import QGCT.Quantum.SatBlockDegree

/-!
# Reusable storage and a stack of single-use wires
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {U : Finset (Wire L m)} {W : List (Wire L m)}

def value (e : BitString n → BitString L) (P : Program signature L m) (w : Wire L m) :
    BooleanFunction n := fun x => P.trace interpretation (e x) w

def minimum (f : BooleanFunction n) :=
  sInf {k : ℕ | ∃ F : Formula signature n, F.leafSize ≤ k ∧ ∀ x, F.eval interpretation x = f x}

lemma minimum_eq (C : Circuit signature L 1) (e : BitString n → BitString L)
    (w : Wire L C.size) :
    minimum (value e C.program w) = SatConditional.least C e w univ := by
  unfold minimum SatConditional.least SatConditional.options
  simp only [mem_univ,forall_const,observe,value]

def price (e : BitString n → BitString L) (η : ℕ → ℕ) (P : Program signature L m) :
    Wire L m → ℕ
  | .input _ => 0
  | .gate i => η (minimum (value e P (.gate i)))

/-- Each wire outside U has at most one consumer, including any live
copy on the stack. Only U may supply a value many times. -/
structure Frame (e : BitString n → BitString L) (η : ℕ → ℕ)
    (P : Program signature L m) (U : Finset (Wire L m)) (W : List (Wire L m))
    (S : Set (BooleanFunction n)) (R : List (BooleanFunction n)) (g p : ℕ) : Prop where
  size : m ≤ g
  storage : ∀ f ∈ S, ∃ w ∈ U, value e P w = f
  stack : W.map (value e P) = R
  privateUse : ∀ w ∉ U, readers P w + W.count w ≤ 1
  bound : (∑ w ∈ U, price e η P w) ≤ p

def Ready (e : BitString n → BitString L) (η : ℕ → ℕ)
    (S : Set (BooleanFunction n)) (R : List (BooleanFunction n)) (g p : ℕ) :=
  ∃ (m : ℕ) (P : Program signature L m) (U : Finset (Wire L m)) (W : List (Wire L m)),
    Frame e η P U W S R g p

lemma Ready.weaken {g' p' : ℕ} (h : Ready e η S R g p) (hg : g ≤ g') (hp : p ≤ p') :
    Ready e η S R g' p' := by
  obtain ⟨m,P,U,W,h⟩ := h
  exact ⟨m,P,U,W,h.size.trans hg,h.storage,h.stack,h.privateUse,h.bound.trans hp⟩

lemma Ready.load (h : Ready e η S R g p) (hf : f ∈ S) : Ready e η S (f :: R) g p := by
  obtain ⟨m,P,U,W,h⟩ := h
  obtain ⟨w,hw,he⟩ := h.storage f hf
  refine ⟨m,P,U,w :: W,h.size,h.storage,by rw [List.map_cons,he,h.stack],?_,h.bound⟩
  intro v hv
  have hn : w ≠ v := fun he => hv (he ▸ hw)
  simpa [List.count_cons,hn] using h.privateUse v hv


end QGCT.Quantum.SatBlock
