module

public import QGCT.Consistency.Restricted

/-!
# An exponential family of local contradictions at a fixed input length

At the tested length the candidate reports one membership bit for a
language F, with bounded error. Its declared answers on shorter
lengths are unconstrained. Every suffix free of a local contradiction
forces correctness on an entire column of genuine SAT instances.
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

open Cslib.Probability

def Reports (P : MultiTapePTM k Bool Q) (F : Set Word) (m T S : ℕ) :=
  ∀ x : Word, x.length = m → P.toNTM.RunsInTime x T ∧ P.toNTM.RunsInSpace x S ∧
    2/3 ≤ ProbComp.eval (P.runClosed T x) [indicator F x]

def signals (G : Set Word) (E : Finset Word) (d p q : ℕ) :=
  remains G E 3 (raw d) (4*d+2) (Parity.length d p q) (@suffix d p q)

theorem survives {E : Finset Word} (he : Edits F G E (Parity.length d p q)) :
    2^d ≤ (clear F d p q).card + E.card + (signals G E d p q).card := by
  simpa only [BitString.card,clear,signals] using
    (separated d p q).resists 3 (raw d) (4*d+2) he

theorem Reports.bounds (H : Reports P F m T S) (he : Parity.length d p q = m) :
    Bounds P d p q T S := by
  have hh (z : Point d) := H (input p q z) ((word_length z.1 z.2).trans he)
  exact ⟨fun z => (hh z).1,fun z => (hh z).2.1⟩

theorem Reports.accurate (H : Reports P F m T S) (he : Parity.length d p q = m) :
    Accurate P p q T (clear F d p q) := by
  intro z hz
  have hr : Right F (input p q z) := clear_correct (mem_cells.mp hz) _
  have hx : indicator F (input p q z) = indicator sat.language (input p q z) := by
    unfold indicator
    exact if_congr hr rfl rfl
  rw [Coins.chance,← hx]
  exact (H _ ((word_length z.1 z.2).trans he)).2.2

theorem Reports.cost [Finite Q] (H : Reports P F m T S) (he : Parity.length d p q = m)
    (hh : 16 ≤ h) (hc : 2^h ≤ (clear F d p q).card) :
    gapLength p q*h ≤ 8*(costBits k Q T S*T) :=
  restricted (H.bounds he) hh hc (H.accurate he)

theorem Reports.forces [Finite Q] (H : Reports P F m T S) (he : Parity.length d p q = m)
    (hh : 16 ≤ h) (hb : 8*(costBits k Q T S*T) < gapLength p q*h)
    {E : Finset Word} (hg : Edits F G E m) :
    2^d < 2^h + E.card + (signals G E d p q).card := by
  have hc : (clear F d p q).card < 2^h := lt_of_not_ge fun h => hb.not_ge (H.cost he hh h)
  have hu := survives (d := d) (p := p) (q := q) (by rw [he]; exact hg :
    Edits F G E (Parity.length d p q))
  omega


end Panel

end QGCT.Consistency
