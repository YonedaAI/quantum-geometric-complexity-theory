module

public import QGCT.Quantum.Unbranched
public import Cslib.Computability.Circuit.Synthesis

/-!
# Constant propagation in De Morgan DAGs

Upon fixing any collection of inputs, a gate with at least one constant argument
becomes constant or agrees with an earlier wire. Rebuild just the
nonconstant wire functions, retaining each one for all later uses.
No new constant gates are needed when the restricted output varies.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Elimination

variable {n : ℕ} {C : Circuit signature n 1} {i : Fin n} {b : Bool} {f : BooleanFunction n}

def pin (i : Fin n) (b : Bool) (f : BooleanFunction n) : BooleanFunction n :=
  fun x => f (Function.update x i b)

def Constant (f : BooleanFunction n) : Prop := ∃ c, ∀ x, f x = c

def value (C : Circuit signature n 1) (i : Fin n) (b : Bool) (w : Wire n C.size) :
    BooleanFunction n :=
  fun x => C.program.trace interpretation (Function.update x i b) w

lemma value_gate (g : Fin C.size) :
    value C i b (.gate g) = fun x => interpretation (C.program.lines g).op
      (fun a => value C i b ((C.program.lines g).wires a) x) :=
  funext fun _ => C.program.trace_gate _ _ g

lemma fixed_input (C : Circuit signature n 1) (i : Fin n) (b : Bool) :
    Constant (value C i b (.input i)) := ⟨b, fun x => by simp [value]⟩

def free (C : Circuit signature n 1) (i : Fin n) (b : Bool) (g : Fin C.size) : Prop :=
  ∃ a, Constant (value C i b ((C.program.lines g).wires a))

private lemma both (a : Fin 2) : a = 0 ∨ a = 1 := by omega

/-- An unfixed output with a constant argument is already available. -/
lemma bypass (op : Op) (a : Fin (signature.Arity op))
    (v : Fin (signature.Arity op) → BooleanFunction n)
    (ha : Constant (v a))
    (h : ¬Constant (fun x => interpretation op (fun j => v j x))) :
    ∃ j, (fun x => interpretation op (fun k => v k x)) = v j := by
  obtain ⟨c, hc⟩ := ha
  cases op with
  | const z => exact a.elim0
  | not =>
    have he : a = 0 := Subsingleton.elim _ _
    subst a
    exact (h ⟨!c, fun x => by simp [interpretation, hc]⟩).elim
  | and =>
    have he : a = 0 ∨ a = 1 := both a
    rcases he with rfl | rfl
    · cases c
      · exact (h ⟨false, fun x => by simp [interpretation, hc]⟩).elim
      · exact ⟨1, funext fun x => by simp [interpretation, hc]⟩
    · cases c
      · exact (h ⟨false, fun x => by simp [interpretation, hc]⟩).elim
      · exact ⟨0, funext fun x => by simp [interpretation, hc]⟩
  | or =>
    have he : a = 0 ∨ a = 1 := both a
    rcases he with rfl | rfl
    · cases c
      · exact ⟨1, funext fun x => by simp [interpretation, hc]⟩
      · exact (h ⟨true, fun x => by simp [interpretation, hc]⟩).elim
    · cases c
      · exact ⟨0, funext fun x => by simp [interpretation, hc]⟩
      · exact (h ⟨true, fun x => by simp [interpretation, hc]⟩).elim

/-- Every coordinate of the assignment is fixed or left untouched. -/
def Restriction (α : BitString n → BitString n) : Prop :=
  ∀ i, Constant (fun x => α x i) ∨ ∀ x, α x i = x i

def valueOn (C : Circuit signature n 1) (α : BitString n → BitString n) (w : Wire n C.size) :
    BooleanFunction n := fun x => C.program.trace interpretation (α x) w

variable {α : BitString n → BitString n}

lemma valueOn_gate (g : Fin C.size) :
    valueOn C α (.gate g) = fun x => interpretation (C.program.lines g).op
      (fun a => valueOn C α ((C.program.lines g).wires a) x) :=
  funext fun _ => C.program.trace_gate _ _ g

def freeOn (C : Circuit signature n 1) (α : BitString n → BitString n) (g : Fin C.size) : Prop :=
  ∃ a, Constant (valueOn C α ((C.program.lines g).wires a))

def needed (C : Circuit signature n 1) (α : BitString n → BitString n) (k : ℕ) :
    Set (BooleanFunction n) :=
  {h | ¬Constant h ∧ ∃ w, w.rank ≤ k ∧ valueOn C α w = h}

lemma needed_earlier (g : Fin C.size) (a : Fin (signature.Arity (C.program.lines g).op))
    (ha : ¬Constant (valueOn C α ((C.program.lines g).wires a))) :
    valueOn C α ((C.program.lines g).wires a) ∈ needed C α g.val :=
  ⟨ha, _, Nat.lt_succ_iff.mp (C.rank_lt_of_slotWire_eq (s := ⟨g, a⟩) rfl), rfl⟩

lemma synthesize_gate (T : Finset (Fin C.size)) (ht : ∀ g ∈ T, freeOn C α g)
    (g : Fin C.size) (hg : ¬Constant (valueOn C α (.gate g))) :
    Synthesis interpretation (inputs n ∪ needed C α g.val)
      {valueOn C α (.gate g)} (if g ∈ T then 0 else 1) := by
  by_cases h : freeOn C α g
  · obtain ⟨a, ha⟩ := h
    rw [valueOn_gate] at hg ⊢
    obtain ⟨j, hj⟩ := bypass _ a (fun j => valueOn C α ((C.program.lines g).wires j)) ha hg
    rw [hj] at hg ⊢
    exact (Synthesis.of_mem (I := interpretation)
      (s := inputs n ∪ needed C α g.val) (Or.inr (needed_earlier g j hg))).mono
        Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
  have hnot : g ∉ T := fun hmem => h (ht _ hmem)
  rw [ite_eq_right hnot, valueOn_gate]
  exact Synthesis.gate _ (fun a => valueOn C α ((C.program.lines g).wires a))
    (fun a => Or.inr (needed_earlier g a (fun ha => h ⟨a, ha⟩)))

lemma synthesize_initial (C : Circuit signature n 1) (ha : Restriction α) :
    Synthesis interpretation (inputs n) (needed C α 0) 0 := by
  apply Synthesis.of_subset
  rintro _ ⟨h, w, hw, rfl⟩
  cases w with
  | gate g => simp [Wire.rank] at hw
  | input j =>
    rcases ha j with hj | hj
    · exact (h hj).elim
    · exact ⟨j, funext fun x => (hj x).symm⟩

lemma synthesize_prefix (ha : Restriction α) (T : Finset (Fin C.size)) (ht : ∀ g ∈ T, freeOn C α g)
    (k : ℕ) (hk : k ≤ C.size) :
    Synthesis interpretation (inputs n) (needed C α k) (Tᶜ.filter (fun g => g.val < k)).card := by
  induction k with
  | zero => simpa using synthesize_initial C ha
  | succ k ih =>
    let g : Fin C.size := ⟨k, hk⟩
    have he : (Tᶜ.filter fun g => g.val < k + 1).card =
        (Tᶜ.filter fun g => g.val < k).card + if g ∈ T then 0 else 1 := by
      by_cases h : g ∈ T
      · rw [ite_eq_left h, add_zero]
        congr 1
        ext u
        simp only [mem_filter, mem_compl]
        have hh : u.val = k → u ∈ T := fun he => (show u = g from Fin.ext he).symm ▸ h
        by_cases hu : u.val = k
        · simp [hh hu]
        rw [show (u.val < k + 1) = (u.val < k) by apply propext; omega]
      · rw [ite_eq_right h]
        have hs : (Tᶜ.filter fun g => g.val < k + 1) =
            insert g (Tᶜ.filter fun g => g.val < k) := by
          ext u
          simp only [mem_insert, mem_filter, mem_compl]
          have he : u = g ↔ u.val = k := Fin.ext_iff
          by_cases hu : u.val = k
          · simp [he.mpr hu, h, g]
          rw [he, show (u.val < k + 1) = (u.val < k) by apply propext; omega]
          simp [hu]
        rw [hs, card_insert_of_notMem (by simp [g])]
    rw [he]
    have hs := ih (Nat.le_of_succ_le hk)
    have hsub : needed C α (k+1) ⊆ needed C α k ∪
        {h | ¬Constant h ∧ h = valueOn C α (.gate g)} := by
      rintro u ⟨hv, w, hw, rfl⟩
      by_cases he : w.rank ≤ k
      · exact Or.inl ⟨hv, w, he, rfl⟩
      right
      refine ⟨hv, ?_⟩
      have hw' : w = Wire.gate g := by
        cases w with
        | input j => simp [Wire.rank] at he
        | gate l =>
          have hval : l.val = k := by simp [Wire.rank] at hw he; omega
          rw [show l = g from Fin.ext hval]
      rw [hw']
    by_cases hc : Constant (valueOn C α (.gate g))
    · refine hs.mono Set.Subset.rfl ?_ (Nat.le_add_right _ _)
      intro u hu
      rcases hsub hu with h | ⟨h, he'⟩
      · exact h
      · exact (h (he'.symm ▸ hc)).elim
    refine (hs.comp (synthesize_gate T ht g hc)).mono Set.Subset.rfl ?_ le_rfl
    intro u hu
    exact (hsub hu).imp id (fun h => h.2)

theorem complexity_restriction_le (ha : Restriction α) (hc : C.Computes interpretation (single f))
    (h : ¬Constant (f ∘ α)) (T : Finset (Fin C.size)) (ht : ∀ g ∈ T, freeOn C α g) :
    complexity interpretation (single (f ∘ α)) + T.card ≤ C.size := by
  have hv : valueOn C α (C.outputs 0) = f ∘ α :=
    funext fun x => congrFun (hc (α x)) 0
  have hr : (C.outputs 0).rank ≤ C.size := by
    cases C.outputs 0 with
    | input j => exact Nat.zero_le _
    | gate l => exact l.isLt
  have hs : Synthesis interpretation (inputs n) {f ∘ α} Tᶜ.card := by
    refine (synthesize_prefix ha T ht C.size le_rfl).mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr ⟨h, C.outputs 0, hr, hv⟩) (card_filter_le _ _)
  obtain ⟨C', hc', hs'⟩ := hs.exists_circuit
  have hle := (complexity_le_of_computes C' hc').trans hs'
  have hsum := card_add_card_compl T
  rw [Fintype.card_fin] at hsum
  omega

theorem complexity_pin_le (hc : C.Computes interpretation (single f))
    (h : ¬Constant (pin i b f)) (T : Finset (Fin C.size)) (ht : ∀ g ∈ T, free C i b g) :
    complexity interpretation (single (pin i b f)) + T.card ≤ C.size := by
  have ha : Restriction (fun x => Function.update x i b) := by
    intro j
    by_cases hj : j = i
    · exact Or.inl ⟨b,fun x => by simp [hj]⟩
    · exact Or.inr (fun x => Function.update_of_ne hj _ _)
  exact complexity_restriction_le ha hc h T ht

end QGCT.Quantum.Elimination
