module

public import QGCT.Consistency.Padding

/-!
# Four restrictions with a common tag

A square consists of four words sharing every bit except two
designated positions. For each positive corner the witness
supports for the different tags must be disjoint. No disjointness
between two different corners is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


structure Square (r i j m : ℕ) where
  left : BitString r → Word
  mid : BitString r → Word
  right : BitString r → Word
  phase : Bool
  start : ∀ u, (left u).length = i
  gap : ∀ u, i+1+(mid u).length = j
  stop : ∀ u, j+1+(right u).length = m
  parity : ∀ a b u, fill (left u) (mid u) (right u) a b ∈ Prefix.sat.language ↔
    (a ^^ b) = phase
  separated : ∀ a b {u v} {w : BitString m},
    Relay.row m (fill (left u) (mid u) (right u) a b) w = true →
    Relay.row m (fill (left v) (mid v) (right v) a b) w = true → u = v

variable {i : ℕ} (S : Square r i j m)

def Square.word (u : BitString r) (a b : Bool) := fill (S.left u) (S.mid u) (S.right u) a b

theorem Square.length (u : BitString r) (a b : Bool) : (S.word u a b).length = m := by
  rw [word,filled,S.start,S.gap,S.stop]

theorem prepare (X Y Z : BitString r → Word) (e : Bool)
    (hx : ∀ u, (X u).length = i) (hy : ∀ u, i+1+(Y u).length = j)
    (hz : ∀ u, j+1+(Z u).length = m)
    (h : ∀ a b, ∃ P : Assignment → Prop,
      Tagged (fun u => fill (X u) (Y u) (Z u) a b) P ∧
      (∀ τ, P τ → (a ^^ b) = e) ∧
      ((a ^^ b) = e → ∃ σ, ∀ τ, Agrees τ σ → P τ)) :
    Nonempty (Square r i j m) := by
  refine ⟨X,Y,Z,e,hx,hy,hz,?_,?_⟩
  · intro a b u
    obtain ⟨P,hp,hn,hs⟩ := h a b
    exact hp.correct u hn hs
  intro a b u v w ha hb
  obtain ⟨P,hp,_⟩ := h a b
  exact hp.separate ha hb

end Window

end Locks

end QGCT.Consistency
