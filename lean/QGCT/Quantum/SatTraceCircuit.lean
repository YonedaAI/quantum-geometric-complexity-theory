module

public import QGCT.Quantum.SatTraceCoalition

/-!
# Simultaneous tests on the wires of an unrestricted SAT circuit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

abbrev DAG (p : Program signature n k) := Circuit signature (width p) 1

variable {C : DAG p}

def Solves (p : Program signature n k) (C : DAG p) :=
  C.Computes interpretation (single (Prefix.sat.language.slice (width p)))

def actual (p : Program signature n k) (C : DAG p) (s : Signs n k) :=
  C.eval interpretation (word p s) 0

def signals (p : Program signature n k) (C : DAG p) (x : BitString n) :=
  C.program.trace interpretation (word p (trace p x))

lemma Solves.eval (hc : Solves p C) (s : Signs n k) :
    actual p C s = true ↔ Accepts p s := by
  rw [actual,hc,single_apply]
  rfl

lemma Solves.reject (hc : Solves p C) (s : Signs n k) :
    actual p C s = false ↔ ¬Accepts p s := by
  rw [← hc.eval,Bool.not_eq_true]

lemma Solves.trace (hc : Solves p C) (x : BitString n) :
    actual p C (SatTrace.trace p x) = true :=
  (hc.eval _).mpr (accepts_trace _ _)

/-- Both endpoints are accepted. They agree at every nominated original
DAG wire. Both mixed words fail for every nominated split. -/
def trials (p : Program signature n k) (C : DAG p) (x : BitString n)
    (P : Finset (Wire (width p) C.size)) (J : Finset (Block n k)) :=
  univ.filter fun y =>
    actual p C (trace p x) = true ∧ actual p C (trace p y) = true ∧
    matchBits (signals p C x) (signals p C y) P ∧
    ∀ S ∈ J, actual p C (mix S (trace p y) (trace p x)) = false ∧
      actual p C (mix S (trace p x) (trace p y)) = false

lemma Solves.trials_eq (hc : Solves p C) (x : BitString n)
    (P : Finset (Wire (width p) C.size)) (J : Finset (Block n k)) :
    trials p C x P J =
      nonzero (fun y => matching ℚ (signals p C x) (signals p C y) P) ∩ repel p x (twoWays J) := by
  ext
  simp [trials,nonzero,matching_ne_zero,both_ways,hc.trace,hc.reject]

variable {q : Program signature (288*m) k} {D : DAG q}

/-- For *every* unrestricted SAT circuit, with no bound on its size,
one exceptional set suffices for every simultaneous choice of positions,
gates and balanced partitions. -/
theorem Good.unrestricted (hq : Good m q) (hm : 0 < m) (hc : Solves q D) :
    ∃ E : Finset (BitString (288*m)), E.card ≤ 2^(264*m) ∧
      ∀ x ∉ E, ∀ P : Finset (Wire (width q) D.size),
        P.card ≤ tests m (width q + D.size) →
        ∀ J : Finset (Block (288*m) k), J.card ≤ 2^(22*m) →
          (∀ S ∈ J, Balanced (96*m) S) →
          2^(215*m) < (trials q D x P J).card := by
  refine ⟨_,exceptions_card ℚ (signals q D),?_⟩
  intro x hx P hp J hj hb
  rw [hc.trials_eq]
  rw [← wire_card] at hp
  exact hq.repel_bound hm hx J hj hb (match_mem ℚ _ hp)
    ((matching_ne_zero _ _ _).mpr fun _ _ => rfl)

/-- On all but exponentially few accepted words, the success predicate
after mixing has no low-degree representative on the full trace of the
original circuit. Even a one-sided support certificate is impossible. -/
theorem Good.no_certificate (hq : Good m q) (hm : 0 < m) (hc : Solves q D)
    (K : Type) [Field K] :
    ∃ E : Finset (BitString (288*m)), E.card ≤ 2^(264*m) ∧
      ∀ x ∉ E, ∀ S : Block (288*m) k, Balanced (96*m) S →
        ∀ g ∈ products K (signals q D) (tests m (width q+D.size)), g x ≠ 0 →
          2^(215*m) < (univ.filter fun y => g y ≠ 0 ∧
            actual q D (mix S (trace q y) (trace q x)) = false).card := by
  refine ⟨_,exceptions_card K (signals q D),?_⟩
  intro x hx S hb g hg he
  rw [← wire_card] at hg
  have hu := hq.observables hm hx hb hg he
  refine hu.trans_eq (congrArg Finset.card ?_)
  ext
  simp [nonzero,crossing,hc.reject]

end QGCT.Quantum.SatTrace
