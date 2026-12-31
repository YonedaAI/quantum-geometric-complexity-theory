module

public import QGCT.Catalog.SATWitnessReach

/-!
# A three-resource lower bound on the binary SAT language

The verifier uses precisely the framing and online fair-coin
semantics in CSLib. The witness is existentially chosen before the
randomness. The time and space budgets are indexed by the unframed
instance length and apply to every witness.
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

variable {l t s : ℕ → ℕ}

def Checks (P : MultiTapePTM k Bool Q) (l t s : ℕ → ℕ) :=
  P.VerifiesWithBoundedErrorInTimeAndSpace encBits sat.language
    (fun x => l x.length) (fun x => t x.length) (fun x => s x.length)

theorem Checks.panel (H : Checks P l t s) (he : Parity.length d p q = m) :
    Verifier P d p q (l m) (t m) (s m) (1/3) := by
  have len (z : Point d) : (input p q z).length = m :=
    (word_length z.1 z.2).trans he
  have sat_iff (z : Point d) :
      input p q z ∈ (sat.language : Set (List Bool)) ↔ Parity.target z = true :=
    word_sat p q z.1 z.2
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro z w
    have hh := (H (input p q z)).1 w
    simp only [len z] at hh
    exact P.runsInTime_toNTM_iff.mpr hh.1
  · intro z w
    have hh := (H (input p q z)).1 w
    simp only [len z] at hh
    exact hh.2
  · intro z hz
    obtain ⟨w,hw,hs⟩ := (H (input p q z)).2.1 ((sat_iff z).mpr hz)
    simp only [len z] at hw hs
    exact ⟨w,hw,(sufficient P (t m) (pair p q w z) true).mp hs⟩
  intro z hz w
  have hn : input p q z ∉ (sat.language : Set (List Bool)) :=
    fun h => Bool.false_ne_true (hz.symm.trans ((sat_iff z).mp h))
  have hh := (H (input p q z)).2.2 hn w
  simp only [len z] at hh
  have hv := (sufficient P (t m) (pair p q w z) false).mp hh
  linarith [disjoint P (t m) (pair p q w z)]

theorem convert (hm : 8*factor m ≤ m) (hg : m ≤ 2*gapLength p q)
    (hb : gapLength p q*(2*Parity.size m) ≤ 34*b) :
    m^2 ≤ 34816*(m.size+4)*b := by
  have hu := (size_bounds hm).2.2
  have hv := Nat.mul_le_mul hu.le hg
  rw [pow_two]
  calc
    _ ≤ (2*Parity.size m*factor m)*(2*gapLength p q) := hv
    _ = 2*factor m*(gapLength p q*(2*Parity.size m)) := by ring
    _ ≤ 2*factor m*(34*b) := Nat.mul_le_mul_left _ hb
    _ = _ := by unfold factor; ring

theorem Checks.required [Finite Q] (H : Checks P l t s) (hm : 86016 ≤ m) :
    m^2 ≤ 34816*(m.size+4)*((l m+5)*(costBits k Q (t m) (s m)*t m)) := by
  have hv := Coins.threshold hm
  obtain ⟨p,q,he,hg⟩ := Parity.every_length hv
  exact convert hv hg ((H.panel he).product (by omega) (by have := (size_bounds hv).1; omega))

theorem verifier [Finite Q]
    (H : P.VerifiesWithBoundedErrorInTimeAndSpace encBits sat.language
      (fun x => l x.length) (fun x => t x.length) (fun x => s x.length))
    (hm : 86016 ≤ m) :
    m^2 ≤ 34816*(m.size+4)*((l m+5)*(costBits k Q (t m) (s m)*t m)) :=
  Checks.required (l := l) (t := t) (s := s) H hm


end Witness

end QGCT.Catalog.Split
