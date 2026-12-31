module

public import QGCT.Consistency.Tests

/-!
# How many complete columns can a candidate answer?

The following capacity bound only uses the root answers. It
continues to apply to any subsequent choice of shorter answers,
including uncomputable choices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {h a T S : ℕ} {Q : Type}
  {P : MultiTapePTM k Bool Q}

def honest (F : Set Word) (d p q : ℕ) :=
  univ.filter (fun v : BitString d => ∀ u, Right F (Parity.word p q u v))

def Sparse (F : Set Word) (d p q h : ℕ) := (honest F d p q).card < 2^h

theorem Reports.honest (R : Reports P F m T S) (he : Parity.length d p q = m) :
    Accurate P p q T (honest F d p q) := by
  intro z hz
  have hr : Right F (input p q z) := (mem_filter.mp (mem_cells.mp hz)).2 _
  have hx : indicator F (input p q z) = indicator sat.language (input p q z) := by
    unfold indicator
    exact if_congr hr rfl rfl
  rw [Coins.chance,← hx]
  exact (R _ ((word_length z.1 z.2).trans he)).2.2

theorem Reports.sparse [Finite Q] (R : Reports P F m T S) (he : Parity.length d p q = m)
    (hh : 16 ≤ h) (hb : 8*(costBits k Q T S*T) < gapLength p q*h) :
    Sparse F d p q h := by
  exact lt_of_not_ge (fun hc => hb.not_ge (restricted (R.bounds he) hh hc (R.honest he)))

theorem Scene.sparse [Finite Q] (H : Scene m d p q h) (R : Reports P F m T S)
    (hb : light m (costBits k Q T S*T)) : Sparse F d p q h :=
  R.sparse H.placed H.width (H.sufficient _ hb)

theorem Scene.deterministic (H : Scene m d p q h) (R : Cheap F m b)
    (hb : light m b) : Sparse F d p q h := by
  obtain ⟨k,Q,hQ,M,T,S,hs,hc⟩ := R
  exact H.sparse (Panel.deterministic hs) (lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hb)

theorem Scene.price (H : Scene m d p q h) (hb : light m (price F m)) :
    Sparse F d p q h :=
  H.deterministic (price_le.mp le_rfl) hb

def LightReport (F : Set Word) (m : ℕ) :=
  ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (P : MultiTapePTM k Bool Q) (T S : ℕ),
    Reports P F m T S ∧ light m (costBits k Q T S*T)

theorem Scene.limited (H : Scene m d p q h) (R : LightReport F m) :
    Sparse F d p q h := by
  obtain ⟨k,Q,hQ,P,T,S,hr,hb⟩ := R
  exact H.sparse hr hb


end Panel

end QGCT.Consistency
