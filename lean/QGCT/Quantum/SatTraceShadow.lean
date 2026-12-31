module

public import QGCT.Quantum.SatTracePrice

/-!
# An explicit linear-size obstruction to a single-restriction argument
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

variable {L j : ℕ}

/-- Only the designated sign coordinates are examined. -/
def readSigns (p : Program signature n k) (u : BitString (width p)) : Signs n k :=
  fun w => u (pos p w)

@[simp] lemma readSigns_word (p : Program signature n k) (s : Signs n k) :
    readSigns p (word p s) = s := funext fun _ => word_pos _ _ _

def expected (p : Program signature n k) (i : Fin k) (u : BitString (width p)) :=
  interpretation (p.lines i).op fun b => readSigns p u ((p.lines i).wires b)

def violation (p : Program signature n k) (i : Fin k) : Signal (width p) :=
  plus (expected p i) (fun u => readSigns p u (.gate i))

def someViolation (p : Program signature n k) (J : Finset (Fin k)) : Signal (width p) :=
  fun u => decide (∃ i ∈ J, violation p i u = true)

def shadow (p : Program signature n k) : BooleanFunction (width p) :=
  fun u => !(someViolation p univ u)

lemma clear_iff (p : Program signature n k) (u : BitString (width p)) :
    shadow p u = true ↔
      ∀ i, readSigns p u (.gate i) = expected p i u := by
  simp [shadow,someViolation,violation,plus]
  exact forall_congr' fun i => by cases expected p i u <;> cases readSigns p u (.gate i) <;> decide

lemma shadow_iff (p : Program signature n k) (u : BitString (width p)) :
    shadow p u = true ↔ ∃ x, trace p x = readSigns p u := by
  rw [clear_iff]
  constructor
  · intro h
    let z : BitString n := fun i => readSigns p u (.input i)
    refine ⟨z,?_⟩
    funext w
    induction w using p.wire_induction with
    | input i => rfl
    | gate i ih =>
      rw [h,expected,trace,p.trace_gate]
      exact congrArg _ (funext fun b => ih b)
  rintro ⟨x,hx⟩ i
  rw [expected,← hx,trace,p.trace_gate]

/-- Full agreement on every point of the subcube, including all mixed
and rejected words. There is no agreement claim away from it. -/
theorem shadow_agrees (p : Program signature n k) : Agrees p (shadow p) := by
  intro s
  rw [shadow_iff,readSigns_word,Accepts,slice_iff]

open QGCT.Quantum.Parity

lemma violation_gate (p : Program signature n k) (i : Fin k)
    (r : Program signature (width p) j) :
    ∃ q : Program signature (width p) (j+5), Extends r q ∧ Available q (violation p i) := by
  let line : Line signature (width p) j :=
    ⟨(p.lines i).op,fun b => .input (pos p ((p.lines i).wires b))⟩
  have h₀ : Available (r.gate line) (expected p i) :=
    ⟨.gate (Fin.last j),fun _ => Program.eval_gate_last _ _ _ _⟩
  have h₁ : Available (r.gate line) (fun u => readSigns p u (.gate i)) :=
    ⟨.input (pos p (.gate i)),fun _ => rfl⟩
  obtain ⟨q,e,h⟩ := add_gate h₀ h₁
  exact ⟨q,(Extends.step .refl line).trans e,h⟩

lemma someViolation_insert (p : Program signature n k) (J : Finset (Fin k)) (i : Fin k) :
    someViolation p (insert i J) = fun u => violation p i u || someViolation p J u := by
  funext u
  apply Bool.eq_iff_iff.mpr
  simp [someViolation]

lemma violation_program (p : Program signature n k) (J : Finset (Fin k)) :
    ∃ j, ∃ r : Program signature (width p) j, j ≤ 6*J.card+1 ∧
      Available r (someViolation p J) := by
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨r,_,hr⟩ := constant (Program.empty : Program signature (width p) 0)
    have he : someViolation p ∅ = fun _ => false := by funext;simp [someViolation]
    exact ⟨_,r,by simp,by rw [he];exact hr⟩
  | @insert i J hi ih =>
    obtain ⟨j,r,hj,hr⟩ := ih
    obtain ⟨z,e,hw⟩ := violation_gate p i r
    obtain ⟨w,hw⟩ := hw
    obtain ⟨v,hv⟩ := e.keep hr
    refine ⟨_,z.gate (either w v),by rw [card_insert_of_notMem hi];omega,
      .gate (Fin.last (j+5)),?_⟩
    intro u
    rw [someViolation_insert]
    refine (Program.eval_gate_last _ _ _ _).trans ?_
    change (z.trace interpretation u w || z.trace interpretation u v) = _
    rw [hw,hv]

/-- A linear number of ordinary DAG gates suffices for the shadow. This
witness bounds exactly what can follow from this one restriction alone. -/
theorem shadow_small (p : Program signature n k) :
    ∃ C : DAG p, C.size ≤ 6*k+2 ∧ C.Computes interpretation (single (shadow p)) := by
  obtain ⟨j,r,hj,w,hw⟩ := violation_program p univ
  rw [card_univ,Fintype.card_fin] at hj
  let D : DAG p := ⟨r.gate (negate w),fun _ => .gate (Fin.last j)⟩
  refine ⟨D,show j+1 ≤ 6*k+2 by omega,?_⟩
  intro u
  funext i
  refine (Program.eval_gate_last _ _ _ _).trans ?_
  change (!r.trace interpretation u w) = shadow p u
  rw [hw,shadow]

end QGCT.Quantum.SatTrace
