module

public import QGCT.Consistency.Signals
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic

/-!
# Deterministic reports and unit-clause calibration

The local oracle may replace thin answers by the existing executable
unit-clause check. On the hard roots this changes no answer. This
forces actual two-child split failures, with no need to hypothesize
correctness of the original candidate at the leaves.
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

variable {M : MultiTapeTM k Bool Q}

theorem deterministic (H : Slice M F m T S) :
    Reports (MultiTapePTM.ofDeterministic M) F m T S := by
  intro x hx
  have hr := (H x hx).runFrom_of_le le_rfl
  rw [MultiTapePTM.toNTM_ofDeterministic,MultiTapePTM.eval_runClosed_ofDeterministic,
    hr.2,PMF.pure_apply_self]
  exact ⟨MultiTapeTM.runsInTime_of_halted hr.1,(H x hx).2.2,
    ENNReal.div_le_of_le_mul (by norm_num)⟩

def calibrate (F : Set Word) : Set Word :=
  {x | if Thin x then leaf x = true else x ∈ F}

def checked (f : Word → Bool) (x : Word) : Bool :=
  if thin x then leaf x else f x

theorem calibrated (F : Set Word) (hx : Thin x) :
    x ∈ calibrate F ↔ leaf x = true := by simp [calibrate,hx]

theorem checked_iff (f : Word → Bool) (x : Word) :
    x ∈ calibrate {u | f u = true} ↔ checked f x = true := by
  by_cases hx : Thin x <;> simp [checked,calibrate,thin_iff,hx]

theorem calibrated_edits {E : Finset Word} (h : Edits F G E m) :
    Edits (calibrate F) (calibrate G) E m := by
  intro x hx hn
  by_cases ht : Thin x <;> simp [calibrate,ht,h x hx hn]

theorem nonthin (u v : BitString d) (hd : 0 < d) : ¬ Thin (Parity.word p q u v) := by
  intro h
  unfold Thin at h
  rw [Parity.word,← concat,← concat,decode] at h
  let i : Fin d := ⟨0,hd⟩
  have he : check d i.val (u i) false false ∈ series (fun i : Fin d => link d i.val (u i)) :=
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_cons_self⟩
  have hh := h _ (show check d i.val (u i) false false ∈
    chain u ++ filler p q ++ entries v by simp [chain,he])
  simp [check] at hh

theorem Reports.calibrated (H : Reports P F m T S) (he : Parity.length d p q = m)
    (hd : 0 < d) : Accurate P p q T (clear (calibrate F) d p q) := by
  intro z hz
  have hr : Right (calibrate F) (input p q z) := clear_correct (mem_cells.mp hz) _
  have hg : input p q z ∈ F ↔ input p q z ∈ (sat.language : Set Word) := by
    have hn : ¬ Thin (input p q z) := nonthin _ _ hd
    exact (show input p q z ∈ F ↔ input p q z ∈ calibrate F by simp [calibrate,hn]).trans hr
  have hx : indicator F (input p q z) = indicator sat.language (input p q z) := by
    unfold indicator
    exact if_congr hg rfl rfl
  rw [Coins.chance,← hx]
  exact (H _ ((word_length z.1 z.2).trans he)).2.2

theorem Reports.strict [Finite Q] (H : Reports P F m T S) (he : Parity.length d p q = m)
    (hd : 0 < d) (hh : 16 ≤ h) (hb : 8*(costBits k Q T S*T) < gapLength p q*h)
    {E : Finset Word} (hg : Edits F G E m) :
    2^d < 2^h + E.card + (signals (calibrate G) E d p q).card := by
  have hc : (clear (calibrate F) d p q).card < 2^h :=
    lt_of_not_ge fun h => hb.not_ge (restricted (H.bounds he) hh h (H.calibrated he hd))
  have hu := survives (d := d) (p := p) (q := q) (by rw [he]; exact calibrated_edits hg :
    Edits (calibrate F) (calibrate G) E (Parity.length d p q))
  omega


end Panel

end QGCT.Consistency
