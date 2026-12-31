module

public import QGCT.Quantum.FrontierExposure

/-!
# Counting raw leaves of the incoming trees

Take one backward step through a gate and stay put at a raw input.
After d such steps the frontier contains all raw endpoints met so far.
Its size is at most 2^d times the original number of entering wires.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus QGCT.Quantum.Localize

namespace QGCT.Quantum.Frontier

open QGCT.BooleanSemantics

variable {m d : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size} {w : Wire (m*m) C.size}

def parents (C : Circuit signature (m*m) 1) :
    Wire (m*m) C.size → Finset (Wire (m*m) C.size)
  | .input i => {.input i}
  | .gate g => args C g

def incoming (A : Finset (Gain C (arcInputs m))) :=
  externalWires A ∪ (leftovers A).biUnion (args C) ∪ sources C (C.outputs 0)

def layer (A : Finset (Gain C (arcInputs m))) : ℕ → Finset (Wire (m*m) C.size)
  | 0 => incoming A
  | j+1 => (layer A j).biUnion (parents C)

lemma incoming_count (A : Finset (Gain C (arcInputs m))) :
    (incoming A).card ≤ (externalWires A).card+(leftovers A).card+2 := by
  have hu : ((leftovers A).biUnion (args C)).card ≤ (leftovers A).card := by
    refine card_biUnion_le.trans (le_trans ?_ (show ∑ _ ∈ leftovers A, 1 =
      (leftovers A).card by simp).le)
    apply sum_le_sum
    intro g hg
    exact card_image_le.trans (by simpa using
      (Nat.le_of_lt_succ (mem_filter.mp (mem_sdiff.mp hg).1).2))
  have ho : (sources C (C.outputs 0)).card ≤ 2 := by
    cases C.outputs 0 with
    | input _ => exact Nat.zero_le _
    | gate _ => exact card_args _ _
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left hu _)) ho)

lemma layer_count (A : Finset (Gain C (arcInputs m))) (d : ℕ) :
    (layer A d).card ≤ 2^d * (incoming A).card := by
  induction d with
  | zero => simp [layer]
  | succ d ih =>
    have hh (w : Wire (m*m) C.size) : (parents C w).card ≤ 2 := by
      cases w with
      | input _ => simp [parents]
      | gate _ => exact card_args _ _
    rw [layer,pow_succ,Nat.mul_right_comm]
    exact card_biUnion_le.trans ((sum_le_sum fun w _ => hh w).trans
      (by simpa using Nat.mul_le_mul_right 2 ih))

private lemma clear (hw : w ∉ inside A) (hl : w ∉ incoming A) (eg : w ∈ args C g) :
    OpenGate A g ∧ Wire.gate g ∉ inside A := by
  have hg : g ∉ covered A := fun h => hl (mem_union_left _ (mem_union_left _
    (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨g,h,eg⟩,hw⟩)))
  have hbin : g ∉ Bridge.unary C := fun h => hl (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨g,mem_sdiff.mpr ⟨h,hg⟩,eg⟩)))
  have ho : C.outputs 0 ≠ .gate g := fun he => hl (mem_union_right _ (by rw [he];exact eg))
  exact ⟨⟨le_of_not_gt (fun h => hbin (mem_filter.mpr ⟨mem_univ _,h⟩)),ho,
    fun h => hg (spent_sub _ h)⟩,mt gate_inside.mp hg⟩

lemma away (hw : w ∉ inside A) (hl : ∀ j < d, w ∉ layer A j) : Safe A d w := by
  induction d generalizing w with
  | zero => exact trivial
  | succ d ih =>
    intro g eg
    obtain ⟨hg,hn⟩ := clear hw (hl 0 (by omega)) eg
    refine ⟨hg,ih hn ?_⟩
    intro j hj h
    exact hl (j+1) (by omega) (mem_biUnion.mpr ⟨.gate g,h,eg⟩)

lemma safe_input {i} (hi : i ∉ used A) (hl : Wire.input i ∉ layer A d) :
    Safe A (d+1) (.input i) := by
  refine away (mt input_inside.mp hi) ?_
  intro j hj h
  apply hl
  have hj' := Nat.le_of_lt_succ hj
  clear hl hj
  induction d, hj' using Nat.le_induction with
  | base => exact h
  | succ d _ ih =>
    exact mem_biUnion.mpr ⟨.input i,ih,mem_singleton_self _⟩

end QGCT.Quantum.Frontier
