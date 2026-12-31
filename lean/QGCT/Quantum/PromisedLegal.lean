module

public import QGCT.Quantum.PromisedBlock

/-!
# Legality of the guarded program
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

variable {n s : ℕ} {C : Circuit signature n 1} {H : Finset (Fin C.size)}
  {z x : BitString n} {T : Finset (Fin n)} {g : Fin C.size}
  {P : BitString n → Prop}

open QGCT.Quantum.Localize (Fits)

private lemma lower (g : Fin s) {a b : Fin 18} (h : a < b) :
    (ref (n:=n) g a).rank ≤ (loc g b).val := by
  change a.val+18*g.val+1 ≤ b.val+18*g.val
  omega

private lemma test_fits (p : Option (Fin n)) (z : BitString n) (k : ℕ) :
    Fits (checkLine (s:=s) z p) k := by
  cases p with
  | none => exact fun i => i.elim0
  | some i =>
    rw [checkLine]
    split
    · exact legal_join _ _ _ _ (Nat.zero_le _) (Nat.zero_le _)
    exact fun _ => Nat.zero_le _

namespace Plan

variable (D : Plan C H z T)

private lemma masked_fits (g : Fin C.size) : Fits (masked g) (loc g 14).val := by
  intro a
  apply lower
  rw [operand]
  split <;> decide

private lemma target_fits (g : Fin C.size) : Fits (D.candidate g) (loc g 16).val := by
  rw [candidate]
  split
  · exact legal_join _ _ _ _ (lower _ (by decide)) (lower _ (by decide))
  · exact fun i => i.elim0
  exact legal_join _ _ _ _ (lower _ (by decide)) (prior (D.legal _ _ (by assumption)) _)

private lemma last_fits (g : Fin C.size) (H : Finset (Fin C.size)) :
    Fits (last H g) (loc g 17).val := by
  rw [last]
  split
  · exact fun a => prior (Surplus.legal C g a) _
  exact legal_join _ _ _ _ (lower _ (by decide)) (lower _ (by decide))

theorem legal_lines : Legal D.lines := by
  intro t
  change Fits _ _
  obtain ⟨⟨g,i⟩,rfl⟩ := finProdFinEquiv.surjective t
  change Fits (D.lines (loc g i)) (loc g i).val
  rw [lines_loc]
  fin_cases i
  · exact test_fits _ _ _
  · exact test_fits _ _ _
  · exact test_fits _ _ _
  · exact test_fits _ _ _
  · exact test_fits _ _ _
  · exact test_fits _ _ _
  · exact legal_join _ _ _ _ (lower _ (by decide)) (lower _ (by decide))
  · exact legal_join _ _ _ _ (lower _ (by decide)) (lower _ (by decide))
  · exact legal_join _ _ _ _ (lower _ (by decide)) (lower _ (by decide))
  · exact legal_join _ _ _ _ (lower _ (by decide)) (lower _ (by decide))
  · exact legal_join _ _ _ _ (lower _ (by decide)) (lower _ (by decide))
  · exact fun _ => lower g (show (10:Fin 18) < 11 by decide)
  · exact legal_join _ _ _ _ (lower _ (by decide)) (prior (D.source_prior _ 0) _)
  · exact legal_join _ _ _ _ (lower _ (by decide)) (prior (D.source_prior _ 1) _)
  · exact masked_fits _
  · exact legal_join _ _ _ _ (lower _ (by decide)) (lower _ (by decide))
  · exact D.target_fits _
  exact last_fits _ _

def program : Program signature n (C.size*18) :=
  (program_of_lines D.lines D.legal_lines).choose

lemma program_block (g : Fin C.size) (i : Fin 18) :
    D.program.lines (loc g i) = D.block g i :=
  ((program_of_lines D.lines D.legal_lines).choose_spec _).trans (D.lines_loc _ _)

def circuit : Circuit signature n 1 := ⟨D.program,transfer ∘ C.outputs⟩

def value (x : BitString n) := D.program.trace interpretation x

lemma value_block (x : BitString n) (g : Fin C.size) (i : Fin 18) :
    D.value x (ref g i) = read (D.block g i) (D.value x) := by
  rw [← D.program_block]
  exact D.program.trace_gate _ _ _

end Plan

end QGCT.Quantum.Promised
