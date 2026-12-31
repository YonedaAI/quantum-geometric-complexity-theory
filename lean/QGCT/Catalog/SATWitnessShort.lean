module

public import QGCT.Catalog.SATWitnessEvent

/-!
# Accepting runs with short crossing transcripts

For a fixed certificate, each of the framed middle cuts defines an
acceptance test. Its only extra condition is that the crossing word
at that cut has charge strictly below j.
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

namespace Witness

open Parity

variable {r j a g q : ℕ}

open Coins

variable {P : MultiTapePTM k Bool Q} {w : List Bool} {v : ℝ}

abbrev initial (P : MultiTapePTM k Bool Q) (p q : ℕ) (w : List Bool) (z : Point d) :=
  P.toNTM.initCfg (pair p q w z)

def trace (P : MultiTapePTM k Bool Q) (w : List Bool) (i : Mark p q) (z : Point d)
    (u : BitString T) :=
  scan P (wall d i) (initial P p q w z) (List.ofFn u)

def short (P : MultiTapePTM k Bool Q) (S j : ℕ) (w : List Bool) (i : Mark p q)
    (z : Point d) (u : BitString T) :=
  answer P (pair p q w z) u = [true] ∧
    costBits k Q T S * (trace P w i z u).length < j

def chance (P : MultiTapePTM k Bool Q) (T S j : ℕ) (w : List Bool) (i : Mark p q)
    (z : Point d) :=
  chanceOf (fun u : BitString T => short P S j w i z u)

def drawAt (P : MultiTapePTM k Bool Q) (w : List Bool) (i : Mark p q)
    (σ : Coins.Table T) (z : Point d) :=
  draw P (wall d i) (initial P p q w z) σ

def chosen (P : MultiTapePTM k Bool Q) (d S j : ℕ) (w : List Bool) (i : Mark p q)
    (σ : Coins.Table T) :=
  univ.filter fun z : Point d => short P S j w i z (drawAt P w i σ z)

def key (P : MultiTapePTM k Bool Q) (S : ℕ) (w : List Bool) (i : Mark p q)
    (σ : Coins.Table T) (z : Point d) : Stamp k Q T S :=
  (true,pack (min S (k*(T+1))) (trace P w i z (drawAt P w i σ z)))

structure Budget (P : MultiTapePTM k Bool Q) (d p q T S : ℕ) : Prop where
  time : ∀ (z : Point d) w, P.toNTM.RunsInTime (pair p q w z) T
  space : ∀ (z : Point d) w, P.toNTM.RunsInSpace (pair p q w z) S

variable (H : Budget P d p q T S) (w : List Bool) (i : Mark p q) (σ : Coins.Table T)
include H

theorem Budget.runs (z : Point d) :
    Branch P (wall d i) (expand σ) (initial P p q w z) (0,0)
      (List.ofFn (drawAt P w i σ z)) (answer P (pair p q w z) (drawAt P w i σ z)) :=
  ⟨draw_ok P _ _ σ,P.halted_stepCoins (H.time z w) (by simp),rfl⟩

theorem Budget.fits {z : Point d} (hz : z ∈ chosen P d S j w i σ) :
    ∀ u ∈ trace P w i z (drawAt P w i σ z), SnapshotFits (min S (k*(T+1))) u := by
  refine scan_fits (ca := List.ofFn (drawAt P w i σ z)) (H.space z w)
    (by simp) ?_ (wall d i)
  change (answer P (pair p q w z) (drawAt P w i σ z)).length ≤ 1
  rw [(mem_filter.mp hz).2.1]
  exact le_rfl

theorem Budget.splice {x y : Point d} (hx : x ∈ chosen P d S j w i σ)
    (hy : y ∈ chosen P d S j w i σ) (he : key P S w i σ x = key P S w i σ y) :
    (x.1,y.2) ∈ chosen P d S j w i σ ∧ key P S w i σ (x.1,y.2) = key P S w i σ x := by
  have htr := pack_inj (H.fits w i σ hx) (H.fits w i σ hy) (Prod.mk.inj he).2
  have h₁ := H.runs w i σ x
  have h₂ := H.runs w i σ y
  rw [(mem_filter.mp hx).2.1] at h₁
  rw [(mem_filter.mp hy).2.1] at h₂
  obtain ⟨hv,hc⟩ := Coins.rectangular (wall_pos d i) (left w x y i) (right w x y i)
    h₁ h₂ (H.runs w i σ _) htr
  refine ⟨mem_filter.mpr ⟨mem_univ _,hv,?_⟩,Prod.ext rfl (congrArg (pack _) hc)⟩
  have hh : trace P w i (x.1,y.2) (drawAt P w i σ (x.1,y.2)) =
      trace P w i x (drawAt P w i σ x) := hc
  rw [hh]
  exact (mem_filter.mp hx).2.2


end Witness

end QGCT.Catalog.Split
