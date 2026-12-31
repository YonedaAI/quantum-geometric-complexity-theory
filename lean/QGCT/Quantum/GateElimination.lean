module

public import QGCT.Quantum.GatePropagation
public import QGCT.Quantum.GateRefined

/-!
# Eliminating gates by fixing an essential input

Choose a value that forces one gate reading the selected input.
As both restrictions are nonconstant, this gate has a later consumer
in any circuit without dead gates. Propagation saves at least two gates.
Repeat on a block that leaves the other variables resilient.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (mix)

namespace QGCT.Quantum.Elimination

variable {n : ℕ} {C : Circuit signature n 1} {i : Fin n} {f : BooleanFunction n}
  {E T : Finset (Fin n)}

private lemma both (a : Fin 2) : a = 0 ∨ a = 1 := by omega

lemma force_gate (op : Op) (a : Fin (signature.Arity op)) :
    ∃ b c, ∀ v, v a = b → interpretation op v = c := by
  cases op with
  | const z => exact a.elim0
  | not =>
    have he : a = 0 := Subsingleton.elim _ _
    subst a
    exact ⟨false, true, fun v hv => by simp [interpretation, hv]⟩
  | and =>
    refine ⟨false, false, fun v hv => ?_⟩
    rcases both a with rfl | rfl <;> simp [interpretation, hv]
  | or =>
    refine ⟨true, true, fun v hv => ?_⟩
    rcases both a with rfl | rfl <;> simp [interpretation, hv]

lemma reader {w : Wire n C.size} (h : C.outDeg w ≠ 0) :
    ∃ p : C.Slot, C.slotWire p = w := by
  by_contra! he
  exact h (C.outDeg_eq_zero_iff.mpr he)

lemma forced_gate {p : C.Slot} (hp : C.slotWire p = .input i) :
    ∃ b, Constant (value C i b (.gate p.1)) := by
  rcases p with ⟨g, a⟩
  obtain ⟨b, c, h⟩ := force_gate (C.program.lines g).op a
  refine ⟨b, c, fun x => ?_⟩
  change value C i b (.gate g) x = c
  rw [value_gate]
  apply h
  change (C.program.lines g).wires a = .input i at hp
  rw [hp]
  simp [value]

lemma circuit_step (hc : C.Computes interpretation (single f)) (hn : C.NoDeadGates)
    (hr : Resilient f E 0) (hi : i ∈ E) (hb : ∀ b, ¬Constant (pin i b f)) :
    ∃ b, complexity interpretation (single (pin i b f)) + 2 ≤ C.size := by
  have hnout (w : Wire n C.size) (b : Bool) (h : Constant (value C i b w)) :
      w ≠ C.outputs 0 := by
    rintro rfl
    exact hb b ((show value C i b (C.outputs 0) = pin i b f from
      funext fun x => congrFun (hc (Function.update x i b)) 0) ▸ h)
  have hd := Unbranched.input_used hc hr hi
  rw [Unbranched.uses, ite_eq_right (hnout _ false (fixed_input C i false)), add_zero] at hd
  obtain ⟨p, hp⟩ := reader (Nat.ne_of_gt hd)
  obtain ⟨b, h⟩ := forced_gate hp
  have hd' := Unbranched.gate_used hn p.1
  rw [Unbranched.uses, ite_eq_right (hnout _ b h), add_zero] at hd'
  obtain ⟨q, hq⟩ := reader (Nat.ne_of_gt hd')
  have hne : p.1 ≠ q.1 := by
    have hlt := C.rank_lt_of_slotWire_eq hq
    exact fun he => hlt.ne (congrArg (fun j => (Wire.gate j : Wire n C.size).rank) he)
  have ht : ∀ g ∈ ({p.1, q.1} : Finset (Fin C.size)), free C i b g := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact ⟨p.2, show Constant (value C i b (C.slotWire p)) from hp.symm ▸ fixed_input C i b⟩
    · rw [mem_singleton.mp hg]
      exact ⟨q.2, show Constant (value C i b (C.slotWire q)) from hq.symm ▸ h⟩
  refine ⟨b, ?_⟩
  simpa only [card_pair hne] using complexity_pin_le hc (hb b) _ ht

theorem step (hr : Resilient f E 0) (hi : i ∈ E) (hb : ∀ b, ¬Constant (pin i b f)) :
    ∃ b, complexity interpretation (single (pin i b f)) + 2 ≤
      complexity interpretation (single f) := by
  obtain ⟨C, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  obtain ⟨C', hn, hsize, h, _⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single f) :=
    fun x => (h interpretation x).trans (hc x)
  obtain ⟨b, hb⟩ := circuit_step hc' hn hr hi hb
  exact ⟨b, hb.trans (hsize.trans hs.le)⟩

def restrict (f : BooleanFunction n) (T : Finset (Fin n)) (z : BitString n) : BooleanFunction n :=
  fun x => f (mix T z x)

lemma pin_restrict (hi : i ∉ T) (b : Bool) (z : BitString n) :
    pin i b (restrict f T z) = restrict f (insert i T) (Function.update z i b) := by
  funext x
  unfold pin restrict
  apply congrArg
  funext j
  by_cases hj : j = i
  · subst j; simp [mix, hi]
  simp [mix, hj]

lemma varies {k : ℕ} (hr : Resilient f E k) (he : 0 < E.card) : ¬Constant f := by
  obtain ⟨i, hi⟩ := card_pos.mp he
  obtain ⟨x, y, _, hne⟩ := hr.essential hi
  rintro ⟨c, hc⟩
  exact hne ((hc x).trans (hc y).symm)

theorem block (ht : T ⊆ E) (he : 0 < (E \ T).card)
    (hr : ∀ U ⊆ T, ∀ z, Resilient (restrict f U z) (E \ U) 0) :
    ∃ z, complexity interpretation (single (restrict f T z)) + 2 * T.card ≤
      complexity interpretation (single f) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false, ?_⟩
    have h : restrict f ∅ (fun _ => false) = f := by
      funext x
      unfold restrict
      apply congrArg
      ext j
      simp [mix]
    simp [h]
  | @insert i T hi ih =>
    have he' := he.trans_le (card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert i T)))
    obtain ⟨z, hz⟩ := ih ((subset_insert _ _).trans ht) he'
      (fun U hu => hr U (hu.trans (subset_insert _ _)))
    have hr' := hr T (subset_insert _ _) z
    have hi' : i ∈ E \ T := mem_sdiff.mpr ⟨ht (mem_insert_self _ _), hi⟩
    have hb (b : Bool) : ¬Constant (pin i b (restrict f T z)) := by
      rw [pin_restrict hi]
      exact varies (hr _ Subset.rfl _) he
    obtain ⟨b, h⟩ := step hr' hi' hb
    rw [pin_restrict hi] at h
    refine ⟨Function.update z i b, ?_⟩
    rw [card_insert_of_notMem hi]
    omega

/-- The five-thirds baseline improves by a third of the size of any
block that can be fixed arbitrarily while keeping three-bit resilience. -/
theorem resilient_block (ht : T ⊆ E) (he : 1 < (E \ T).card)
    (hr : ∀ U ⊆ T, ∀ z, Resilient (restrict f U z) (E \ U) 3) :
    5 * E.card + T.card ≤ 3 * complexity interpretation (single f) + 3 := by
  obtain ⟨z, hz⟩ := block ht (by omega) (fun U hu z => (hr U hu z).mono (by decide))
  have h := (hr T Subset.rfl z).refined_complexity_bound he
  have hcard := card_sdiff_add_card_eq_card ht
  omega

end QGCT.Quantum.Elimination
