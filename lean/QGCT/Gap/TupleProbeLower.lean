module

public import QGCT.Gap.TupleProbeRun

/-!
# The operational lower bound with all local charges

Apply the projection to an arbitrary multiset execution. Merging
pools never creates a record and an intersection can always
discard a surplus section obtained on the old data rows.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}


variable {A B : Multiset (Pool (n+(k+1)))}

theorem simulate (h : Run (meters n k) A B c) :
    ∃ r, Run (rules n) (A.map images) (B.map images) r ∧ r + bill B ≤ c + bill A := by
  induction h with
  | refl => exact ⟨0,.refl _,le_rfl⟩
  | cons u hu Z _ ih =>
    obtain ⟨r,hr,hh⟩ := ih
    obtain ⟨t,ht,he⟩ := simulate_move u hu
    rw [Multiset.map_add] at hr ⊢
    rw [bill_add] at hh ⊢
    exact ⟨_,(ht.right _).trans hr,by omega⟩

theorem lower (hv : ∀ i, ¬ Static (v i))
    (h : Run (meters n k) (N • {∅}) (N • {{mux v}}) c) :
    batchCost (Set.range v) N + N*(2*k) ≤ c := by
  obtain ⟨r,hr,hh⟩ := simulate h
  simp only [Multiset.map_nsmul,Multiset.map_singleton,images_empty,final_images hv] at hr
  simp only [bill_copies,final_marks hv,events_card,marks_empty,card_empty,mul_zero,add_zero] at hh
  exact (Nat.add_le_add_right (batchCost_le (produces_iff.mpr hr)) _).trans hh

theorem lower_single (hv : ∀ i, ¬ Static (v i))
    (h : Run (meters n k) {∅} {{mux v}} c) :
    poolCost (Set.range v) + 2*k ≤ c := by
  simpa only [batchCost_one,one_mul] using lower hv (N:=1) (by simpa using h : Run _ _ _ c)

def excess (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) := toll U z - 1

def debit : {g : ℕ} → Program signature (n+(k+1)) g → ℕ
  | _, .empty => 0
  | _, .gate p l =>
    debit p + excess (available interpretation p)
      (applyGate l.op (fun i => p.wireFunction interpretation (l.wires i)))

theorem program {g : ℕ} (p : Program signature (n+(k+1)) g) :
    Run (meters n k) {∅} {available interpretation p} (g+debit p) := by
  induction p with
  | empty =>
    have hs : available interpretation (.empty : Program signature (n+(k+1)) 0) ⊆ inputs (n+(k+1)) := by
      rintro _ ⟨w,rfl⟩
      cases w with
      | input i => exact ⟨i,rfl⟩
      | gate i => exact Fin.elim0 i
    exact (read_seed n k).trans (forget hs)
  | @gate g p l ih =>
    let U := available interpretation p
    let w := fun i => p.wireFunction interpretation (l.wires i)
    let z := applyGate l.op w
    have hw (i) : w i ∈ U := ⟨l.wires i,rfl⟩
    have hs : available interpretation (p.gate l) ⊆ insert z U := by
      rintro _ ⟨u,rfl⟩
      cases u with
      | input i => exact Set.mem_insert_of_mem _ ⟨.input i,rfl⟩
      | gate i =>
        induction i using Fin.lastCases with
        | last => apply Set.mem_insert_iff.mpr; left; rw [Program.wireFunction_gate,
            Program.gateFunction_gate_last]; rfl
        | cast j => exact Set.mem_insert_of_mem _ ⟨.gate j,by rw [Program.wireFunction_gate,
            Program.wireFunction_gate,Program.gateFunction_gate_castSucc]⟩
    have he : g+1+debit (p.gate l) = g+debit p+toll U z + 0 := by
      change g+1+(debit p + (toll U z - 1)) = _
      have : 1 ≤ toll U z := le_max_left _ _
      omega
    rw [he]
    exact (ih.trans (issue hw)).trans (forget hs)

theorem program_lower (hv : ∀ i, ¬ Static (v i)) {g : ℕ} {p : Program signature (n+(k+1)) g}
    (hp : mux v ∈ available interpretation p) :
    poolCost (Set.range v) + 2*k ≤ g + debit p :=
  lower_single hv ((program p).trans (forget (Set.singleton_subset_iff.mpr hp)))

end Probe

end QGCT.Gap.Tuple
