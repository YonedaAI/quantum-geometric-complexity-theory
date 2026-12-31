module

public import QGCT.Quantum.LocalizeBlock

/-!
# Topological correctness of the expanded circuit
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g : Fin C.size} {w : Wire n C.size}
  {x : BitString n}

def Fits (L : Line signature n s) (k : ℕ) := ∀ a, (L.wires a).rank ≤ k

private lemma raw_fits (t : Option (Gain C E)) (k : ℕ) :
    Fits (rawTest (s:=s) t) k := by
  cases t with
  | none => exact fun a => a.elim0
  | some p => exact legal_join _ _ _ _ (Nat.zero_le _) (Nat.zero_le _)

private lemma lower (g : Fin s) {a b : Fin 12} (h : a < b) :
    (ref (n:=n) g a).rank ≤ (addr g b).val := by
  change a.val + 12*g.val + 1 ≤ b.val + 12*g.val
  omega

private lemma chosen_lower (g : Fin C.size) (t : Option (Gain C E)) {a b c : Fin 12}
    (ha : a < c) (hb : b < c) : (chooseWire g t a b).rank ≤ (addr g c).val := by
  rw [chooseWire]
  split
  · exact lower g ha
  exact lower g hb

namespace Assignment

variable (M : Assignment A)

private lemma masked_fits (g : Fin C.size) (r : Fin 2) (j : Fin 12) (h : 8 < j) :
    Fits (M.mask g r) (addr g j).val := by
  rw [mask]
  split
  · apply legal_join _ _ _ _ _ (lift_prior (M.child_prior _ _) _)
    apply lower
    split
    · exact (show (7:Fin 12) < 8 by decide).trans h
    exact h
  exact fun a => a.elim0

private lemma synth_fits (g : Fin C.size) :
    Fits (M.synth g) (addr g 11).val := by
  rw [synth]
  split
  · intro a
    apply lower
    rw [index]
    split <;> decide
  intro a
  exact lift_prior (legal C g a) _

theorem legal_lines : Legal M.lines := by
  intro t
  change Fits _ _
  obtain ⟨⟨g,i⟩,rfl⟩ := finProdFinEquiv.surjective t
  change Fits (M.lines (addr g i)) (addr g i).val
  rw [lines_addr]
  fin_cases i
  · exact raw_fits _ _
  · exact fun _ => lower g (show (0:Fin 12) < 1 by decide)
  · exact raw_fits _ _
  · exact fun _ => lower g (show (2:Fin 12) < 3 by decide)
  · exact raw_fits _ _
  · exact fun _ => lower g (show (4:Fin 12) < 5 by decide)
  · exact legal_join _ _ _ _ (chosen_lower _ _ (by decide) (by decide))
      (chosen_lower _ _ (by decide) (by decide))
  · exact legal_join _ _ _ _ (lower _ (by decide)) (chosen_lower _ _ (by decide) (by decide))
  · exact fun _ => lower g (show (7:Fin 12) < 8 by decide)
  · exact M.masked_fits _ _ _ (by decide)
  · exact M.masked_fits _ _ _ (by decide)
  exact M.synth_fits _

def program : Program signature n (C.size*12) :=
  (program_of_lines M.lines M.legal_lines).choose

lemma program_block (g : Fin C.size) (i : Fin 12) :
    M.program.lines (addr g i) = M.block g i :=
  ((program_of_lines M.lines M.legal_lines).choose_spec _).trans (M.lines_addr _ _)

def circuit : Circuit signature n 1 := ⟨M.program,lift ∘ C.outputs⟩

end Assignment

end QGCT.Quantum.Localize
