module

public import QGCT.Quantum.TripodPrune

/-!
# Tracking the users of a private output through local expansion

When every original user is outside the first covered set, no helper wire in the expansion reads the translated gate output.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}
  {H B : Finset (Fin C.size)} {z x : BitString n} {T : Finset (Fin n)}

open scoped Classical

lemma ref_ne (g h : Fin s) {i j : Fin 12} (ne : i ≠ j) : ref (n:=n) g i ≠ ref h j := by
  intro e
  exact ne (congrArg Prod.snd (finProdFinEquiv.injective (Wire.gate.inj e)))

lemma lift_gate {w : Wire n s} {g : Fin s} (he : lift w = ref g 11) : w = .gate g := by
  cases w with
  | input _ => contradiction
  | gate r =>
    exact congrArg Wire.gate (congrArg Prod.fst (finProdFinEquiv.injective (Wire.gate.inj he)))

private def Clean (g : Fin s) (L : Line signature n (s*12)) :=
  ∀ a, L.wires a ≠ ref g 11

private lemma join_clean {u v : Wire n (s*12)} {g : Fin s} (b : Bool)
    (hu : u ≠ ref g 11) (hv : v ≠ ref g 11) : Clean g (Surplus.join b u v) := by
  cases b <;> intro a <;>
    change (if a.val = 0 then u else v) ≠ _ <;> split <;> assumption

private lemma raw_clean (g : Fin s) (t : Option (Gain C E)) : Clean g (rawTest t) := by
  cases t with
  | none => exact fun a => a.elim0
  | some p => exact join_clean _ (by intro e;contradiction) (by intro e;contradiction)

private lemma choose_ne (g h : Fin C.size) (t : Option (Gain C E)) {i j : Fin 12}
    (ni : i ≠ 11) (nj : j ≠ 11) : chooseWire (n:=n) h t i j ≠ ref g 11 := by
  rw [chooseWire]
  split
  · exact ref_ne _ _ ni
  exact ref_ne _ _ nj

variable (M : Assignment A) (ha : Pruned A) (hu : ∀ h, Feeds C g h → h ∉ covered A)

include ha hu

private lemma mask_clean (h : Fin C.size) (r : Fin 2) : Clean g (M.mask h r) := by
  rw [Assignment.mask]
  split
  next on =>
    apply join_clean
    · apply ref_ne
      split <;> decide
    intro e
    have hx := lift_gate e
    rw [Assignment.child] at hx
    split at hx
    next =>
      exact Bool.false_ne_true ((unmasked M ha
        (hu h (mem_image.mpr ⟨_,mem_univ _,hx⟩))).symm.trans on)
    contradiction
  exact fun a => a.elim0

private lemma helper_clean (h : Fin C.size) (i : Fin 12) (hi : i ≠ 11) :
    Clean g (M.block h i) := by
  fin_cases i
  · exact raw_clean _ _
  · exact fun _ => ref_ne h g (show (0:Fin 12) ≠ 11 by decide)
  · exact raw_clean _ _
  · exact fun _ => ref_ne h g (show (2:Fin 12) ≠ 11 by decide)
  · exact raw_clean _ _
  · exact fun _ => ref_ne h g (show (4:Fin 12) ≠ 11 by decide)
  · exact join_clean _ (choose_ne _ _ _ (by decide) (by decide))
      (choose_ne _ _ _ (by decide) (by decide))
  · exact join_clean _ (ref_ne _ _ (by decide)) (choose_ne _ _ _ (by decide) (by decide))
  · exact fun _ => ref_ne h g (show (7:Fin 12) ≠ 11 by decide)
  · exact mask_clean M ha hu _ _
  · exact mask_clean M ha hu _ _
  exact (hi rfl).elim

theorem lifted_user {t : Fin M.circuit.size} (e : Feeds M.circuit (addr g 11) t) :
    ∃ r, Feeds C g r ∧ t = addr r 11 := by
  obtain ⟨⟨h,i⟩,rfl⟩ := (finProdFinEquiv (m:=C.size) (n:=12)).surjective t
  let Appears (L : Line signature n (C.size*12)) := ∃ a, L.wires a = ref g 11
  have he : Appears (M.program.lines (addr h i)) := by
    obtain ⟨a,_,ea⟩ := mem_image.mp e
    exact ⟨a,ea⟩
  rw [M.program_block] at he
  obtain ⟨a,ea⟩ := he
  by_cases hi : i = 11
  swap
  · exact (helper_clean M ha hu h i hi a ea).elim
  subst i
  have ht : Appears (M.synth h) := ⟨a,ea⟩
  rw [Assignment.synth] at ht
  split at ht
  · obtain ⟨b,hb⟩ := ht
    have hi (u) : Assignment.index u ≠ 11 := by
      unfold Assignment.index
      split <;> decide
    exact (ref_ne _ _ (hi _) hb).elim
  obtain ⟨b,hb⟩ := ht
  exact ⟨h,mem_image.mpr ⟨b,mem_univ _,lift_gate hb⟩,rfl⟩

end QGCT.Quantum.Tripod
