module

public import QGCT.Quantum.SatReusePorts

/-!
# Actual reused prefix gates in a binary-cost optimal circuit

This uses CSLib Frontier's parityProgram. The initial trace and
cost inductions follow Samuel Schlesinger's private lemmas in
CslibFrontier.Computability.Circuit.Boolean.Parity (Apache 2.0).
The internal reuse witnesses are needed in addition to final correctness.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

lemma current (hk : k < n) (x : BitString n) :
    (parityProgram k hk).1.trace interpretation x (parityProgram k hk).2 =
      parityOn (Iic ⟨k,hk⟩) x := by
  induction k with
  | zero =>
    have h₀ : Iic (⟨0,hk⟩ : Fin n) = {⟨0,hk⟩} := by
      ext i
      simp [Fin.le_def,Fin.ext_iff]
    simp [parityProgram,Program.trace,h₀]
  | succ k ih =>
    have hj : Iic (⟨k+1,hk⟩ : Fin n) = insert ⟨k+1,hk⟩ (Iic ⟨k,by omega⟩) := by
      ext i
      simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff]
      omega
    rw [hj,parityOn_insert (by simp [Fin.le_def]),← ih (by omega),Bool.xor_comm]
    exact Program.trace_appendXor _ _ _ x

lemma current_cost (hk : k < n) : (parityProgram k hk).1.cost binaryCost = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parityProgram,Program.cost_appendXor,ih]
    omega

lemma current_live (hk : k < n) : Live (parityProgram k hk).1 (parityProgram k hk).2 := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih => exact (ih (by omega)).append _

/-- Make explicit the physical gate, two distinct consumers, and its
truth table. Even later extensions of the program preserve all three. -/
lemma stored (hk : k < n) {j : ℕ} (hj : 0 < j) (hj' : j < k) :
    ∃ g : Fin (4*k), Twice (parityProgram k hk).1 (.gate g) ∧
      ∀ x, (parityProgram k hk).1.trace interpretation x (.gate g) =
        parityOn (Iic ⟨j,hj'.trans hk⟩) x := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk' : k < n := by omega
    let P := (parityProgram k hk').1
    let u := (parityProgram k hk').2
    let v : Wire n (4*k) := .input ⟨k+1,hk⟩
    have hu (w : Wire n (4*k)) (x : BitString n) :
        (P.appendXor u v).trace interpretation x w.castSucc.castSucc.castSucc.castSucc =
        P.trace interpretation x w := by simp only [Program.appendXor,Program.trace_gate_castSucc]
    have hs : ∃ g : Fin (4*k),
        Twice (P.appendXor u v) (Wire.gate g).castSucc.castSucc.castSucc.castSucc ∧
        ∀ x, P.trace interpretation x (.gate g) = parityOn (Iic ⟨j,by omega⟩) x := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hl|he
      · obtain ⟨g,hg,ht⟩ := ih hk' hl
        exact ⟨g,(((hg.extend _).extend _).extend _).extend _,ht⟩
      subst j
      have hg : ∃ g : Fin (4*k), u = .gate g := by
        cases k with
        | zero => omega
        | succ k => exact ⟨Fin.last _,rfl⟩
      obtain ⟨g,hg⟩ := hg
      refine ⟨g,?_,fun x => ?_⟩
      · rw [← hg]
        exact twice_xor _ _ _
      rw [← hg]
      exact current hk' x
    obtain ⟨g,hg,ht⟩ := hs
    exact ⟨g.castSucc.castSucc.castSucc.castSucc,hg,fun x => (hu (.gate g) x).trans (ht x)⟩

def chain (k : ℕ) : Circuit signature (k+1) 1 :=
  ⟨(parityProgram k k.lt_succ_self).1,fun _ => (parityProgram k k.lt_succ_self).2⟩

lemma chain_computes (k : ℕ) :
    (chain k).Computes interpretation (single (parity (k+1))) := by
  intro x
  exact funext fun _ => (current k.lt_succ_self x).trans (congrArg (parityOn · x) Iic_top)

lemma optimal (D : Circuit signature (k+1) 1)
    (h : D.Computes interpretation (single (parity (k+1)))) :
    (chain k).program.cost binaryCost ≤ D.program.cost binaryCost := by
  have he := three_mul_le_cost_of_computes_parity h
  change (parityProgram k _).1.cost binaryCost ≤ _
  rw [current_cost]
  simpa using he

theorem actual {j : ℕ} (hj : 0 < j) (hj' : j < k) :
    ∃ g, Twice (chain k).program (.gate g) ∧ observe (chain k) id (.gate g) =
      parityOn (Iic ⟨j,by omega⟩) := by
  obtain ⟨g,hg,ht⟩ := stored k.lt_succ_self hj hj'
  exact ⟨g,hg,funext ht⟩


end QGCT.Quantum.SatReuse
