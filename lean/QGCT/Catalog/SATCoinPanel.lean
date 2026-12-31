module

public import QGCT.Catalog.SATPartialBound

/-!
# Fixed-table rectangularity on the SAT panel

At each middle cut we sample ordinary runs from the shared random
table. Valid records consist of a verdict and encoded snapshots, and
are closed under splicing even when invalid runs occur elsewhere.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {P : MultiTapePTM k Bool Q} {q j a : ℕ}

structure Bounds (P : MultiTapePTM k Bool Q) (d p q T S : ℕ) : Prop where
  time : ∀ z : Point d, P.toNTM.RunsInTime (input p q z) T
  space : ∀ z : Point d, P.toNTM.RunsInSpace (input p q z) S

abbrev start (P : MultiTapePTM k Bool Q) (p q : ℕ) (z : Point d) :=
  P.toNTM.initCfg (input p q z)

def trial (P : MultiTapePTM k Bool Q) (r : Mark p q) (σ : Table T) (z : Point d) :=
  draw P (Parity.cut d r) (start P p q z) σ

def result (P : MultiTapePTM k Bool Q) (p q : ℕ) (z : Point d) (u : BitString T) :=
  (P.stepCoins (List.ofFn u) (start P p q z)).output

def transcript (P : MultiTapePTM k Bool Q) (r : Mark p q) (z : Point d)
    (u : BitString T) := scan P (Parity.cut d r) (start P p q z) (List.ofFn u)

def bit (o : List Bool) := decide (o = [true])

def valid (o : List Bool) := o = [bit o]

def label (P : MultiTapePTM k Bool Q) (S : ℕ) (r : Mark p q) (z : Point d)
    (u : BitString T) : Stamp k Q T S :=
  (bit (result P p q z u),pack (min S (k*(T+1))) (transcript P r z u))

variable (H : Bounds P d p q T S) (r : Mark p q) (σ : Table T)
include H

theorem Bounds.runs (z : Point d) :
    Branch P (Parity.cut d r) (expand σ) (start P p q z) (0,0)
      (List.ofFn (trial P r σ z)) (result P p q z (trial P r σ z)) :=
  ⟨draw_ok P _ _ σ,P.halted_stepCoins (H.time z) (by simp),rfl⟩

theorem Bounds.fits (z : Point d) (u : BitString T) (hv : valid (result P p q z u)) :
    ∀ w ∈ transcript P r z u, SnapshotFits (min S (k*(T+1))) w := by
  refine scan_fits (ca := List.ofFn u) (H.space z) (by simp) ?_ (Parity.cut d r)
  change (result P p q z u).length ≤ 1
  rw [show result P p q z u = _ from hv]
  exact le_rfl

theorem Bounds.splice {x y : Point d}
    (hx : valid (result P p q x (trial P r σ x)))
    (hy : valid (result P p q y (trial P r σ y)))
    (he : label P S r x (trial P r σ x) = label P S r y (trial P r σ y)) :
    valid (result P p q (x.1,y.2) (trial P r σ (x.1,y.2))) ∧
      label P S r (x.1,y.2) (trial P r σ (x.1,y.2)) = label P S r x (trial P r σ x) := by
  obtain ⟨hg,ht⟩ := Prod.mk.inj he
  have htr := pack_inj (H.fits r _ _ hx) (H.fits r _ _ hy) ht
  have ho := hx.trans ((congrArg (fun a => [a]) hg).trans hy.symm)
  have hx' : Trail.Face (Parity.cut d r) true (input p q x) (input p q (x.1,y.2)) :=
    Trail.from_left (by simp only [input,word_length]) (by simp only [input,Parity.take])
  have hy' : Trail.Face (Parity.cut d r) false (input p q y) (input p q (x.1,y.2)) :=
    Trail.from_right (by simp only [input,word_length]) (by simp only [input,Parity.drop])
  have hu := H.runs r σ y
  rw [← ho] at hu
  obtain ⟨hv,hc⟩ := rectangular (Parity.inside d r).1 hx' hy' (H.runs r σ x) hu
    (H.runs r σ _) htr
  exact ⟨hv.symm ▸ hx,Prod.ext (congrArg bit hv) (congrArg (pack _) hc)⟩

def Bounds.records : Records d (Alphabet k Q T S) where
  label z := label P S r z (trial P r σ z)
  valid z := valid (result P p q z (trial P r σ z))
  mix := H.splice r σ


end Coins

end QGCT.Catalog.Split
