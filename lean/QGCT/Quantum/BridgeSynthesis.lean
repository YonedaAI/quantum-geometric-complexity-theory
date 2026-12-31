module

public import QGCT.Quantum.BridgePromise
public import QGCT.Quantum.GatePropagation

/-!
# Rebuilding a shared circuit on a promise

A surviving gate can be constant, an alias of an earlier surviving
wire, or an ordinary operation on surviving predecessors. Only the
last option needs a gate. Aliases need only be valid on the specified
promise. Two initial constant gates suffice for every substitution.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components QGCT.Quantum.Elimination

namespace QGCT.Quantum.Bridge

variable {n : ℕ} {C : Circuit signature n 1} {M : BitString n → BitString n}
    {P : BitString n → Prop} {D T : Finset (Fin C.size)}

def Live (D : Finset (Fin C.size)) (w : Wire n C.size) :=
  ∀ g, w = .gate g → g ∉ D

def EqualOn (P : BitString n → Prop) (f g : BooleanFunction n) :=
  ∀ x, P x → f x = g x

def FreeStep (C : Circuit signature n 1) (M : BitString n → BitString n)
    (P : BitString n → Prop) (D : Finset (Fin C.size)) (g : Fin C.size) :=
  (∃ b, EqualOn P (valueOn C M (.gate g)) (fun _ => b)) ∨
  ∃ w : Wire n C.size, w.rank ≤ g.val ∧ Live (C:=C) D w ∧
    EqualOn P (valueOn C M (.gate g)) (valueOn C M w)

structure Plan (C : Circuit signature n 1) (M : BitString n → BitString n)
    (P : BitString n → Prop) (D T : Finset (Fin C.size)) : Prop where
  fixed : Restriction M
  output : Live (C:=C) D (C.outputs 0)
  step : ∀ g ∉ D, FreeStep C M P D g ∨
    (g ∉ T ∧ ∀ a, Live (C:=C) D ((C.program.lines g).wires a))

namespace Plan

def base (n : ℕ) : Set (BooleanFunction n) :=
  inputs n ∪ {(fun _ => false),(fun _ => true)}

private lemma const_mem (b : Bool) : (fun _ : BitString n => b) ∈ base n := by
  cases b <;> simp [base]

private lemma initial : Synthesis interpretation (inputs n) (base n) 2 := by
  have add (b : Bool) : Synthesis interpretation (inputs n) {(fun _ => b)} 1 :=
    Synthesis.gate (I:=interpretation) (Op.const b) (fun i => i.elim0) (fun i => i.elim0)
  exact (Synthesis.of_subset Set.Subset.rfl).union ((add false).union (add true))

def Ready (C : Circuit signature n 1) (M : BitString n → BitString n)
    (P : BitString n → Prop) (D : Finset (Fin C.size)) (k : ℕ)
    (A : Set (BooleanFunction n)) :=
  base n ⊆ A ∧ ∀ w : Wire n C.size, w.rank ≤ k → Live (C:=C) D w →
    ∃ f ∈ A, EqualOn P (valueOn C M w) f

variable (h : Plan C M P D T)
include h

private lemma start : Ready C M P D 0 (base n) := by
  refine ⟨Set.Subset.rfl,?_⟩
  intro w hw _
  cases w with
  | input i =>
    rcases h.fixed i with ⟨b,hb⟩ | hi
    · exact ⟨_,const_mem b,fun x _ => hb x⟩
    exact ⟨_,Or.inl ⟨i,rfl⟩,fun x _ => hi x⟩
  | gate g => simp [Wire.rank] at hw

private lemma next {A : Set (BooleanFunction n)} (g : Fin C.size)
    (ha : Ready C M P D g.val A) (hg : g ∉ D) :
    ∃ f, EqualOn P (valueOn C M (.gate g)) f ∧
      Synthesis interpretation (inputs n ∪ A) {f} (if g ∈ T then 0 else 1) := by
  rcases h.step g hg with h' | ⟨ht,hs⟩
  · have hh : ∃ f ∈ A, EqualOn P (valueOn C M (.gate g)) f := by
      rcases h' with ⟨b,hb⟩ | ⟨w,hw,hl,he⟩
      · exact ⟨_,ha.1 (const_mem b),hb⟩
      obtain ⟨f,hf,hf'⟩ := ha.2 w hw hl
      exact ⟨f,hf,fun x hx => (he x hx).trans (hf' x hx)⟩
    obtain ⟨f,hf,hf'⟩ := hh
    exact ⟨f,hf',(Synthesis.of_mem (Or.inr hf)).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)⟩
  have hh (a) := ha.2 _ (Nat.lt_succ_iff.mp
    (C.rank_lt_of_slotWire_eq (s:=⟨g,a⟩) rfl)) (hs a)
  choose v hv he using hh
  rw [ite_eq_right ht]
  refine ⟨_,?_,Synthesis.gate (C.program.lines g).op v (fun i => Or.inr (hv i))⟩
  intro x hx
  rw [valueOn_gate]
  exact congrArg _ (funext fun i => he i x hx)

omit h in
private lemma increment (T : Finset (Fin C.size)) (g : Fin C.size) :
    (Tᶜ.filter fun t => t.val < g.val+1).card =
      (Tᶜ.filter fun t => t.val < g.val).card + if g ∈ T then 0 else 1 := by
  by_cases hg : g ∈ T
  · rw [ite_eq_left hg,add_zero]
    congr 1
    ext t
    simp only [mem_filter,mem_compl]
    have ht : t.val = g.val → t ∈ T := fun h => (show t = g from Fin.ext h).symm ▸ hg
    grind
  rw [ite_eq_right hg]
  have he : (Tᶜ.filter fun t => t.val < g.val+1) =
      insert g (Tᶜ.filter fun t => t.val < g.val) := by
    ext t
    simp only [mem_filter,mem_compl,mem_insert,Fin.ext_iff]
    have ht : t.val = g.val → t ∉ T := fun h => (show t = g from Fin.ext h).symm ▸ hg
    grind
  rw [he,card_insert_of_notMem (by simp)]

private lemma prefix_bank (k : ℕ) (hk : k ≤ C.size) :
    ∃ A, Ready C M P D k A ∧
      Synthesis interpretation (inputs n) A (2+(Tᶜ.filter fun g => g.val < k).card) := by
  induction k with
  | zero => exact ⟨_,h.start,by simpa using (initial (n:=n))⟩
  | succ k ih =>
    let g : Fin C.size := ⟨k,hk⟩
    obtain ⟨A,ha,hs⟩ := ih (Nat.le_of_succ_le hk)
    have right (w : Wire n C.size) (hw : w.rank ≤ k+1) : w.rank ≤ k ∨ w = .gate g := by
      cases w with
      | input i => exact Or.inl (Nat.zero_le _)
      | gate l =>
        simp only [Wire.rank] at hw
        by_cases h : l.val = k
        · exact Or.inr (congrArg Wire.gate (Fin.ext h))
        exact Or.inl (by simp only [Wire.rank];omega)
    by_cases hg : g ∈ D
    · refine ⟨A,⟨ha.1,?_⟩,hs.mono Set.Subset.rfl Set.Subset.rfl (by rw [increment (C:=C) T g];exact Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      intro w hw hl
      exact ha.2 _ ((right w hw).resolve_right (fun e => hl g e hg)) hl
    obtain ⟨f,hf,hf'⟩ := h.next g ha hg
    rw [increment (C:=C) T g,← add_assoc]
    refine ⟨_,⟨ha.1.trans Set.subset_union_left,?_⟩,hs.comp hf'⟩
    intro w hw hl
    rcases right _ hw with hw | rfl
    · obtain ⟨f,hf,hf'⟩ := ha.2 w hw hl
      exact ⟨_,Or.inl hf,hf'⟩
    exact ⟨_,Or.inr rfl,hf⟩

theorem rebuild :
    ∃ (G : Circuit signature n 1) (f : BooleanFunction n), G.Computes interpretation (single f) ∧
      G.size+T.card ≤ C.size+2 ∧ EqualOn P (valueOn C M (C.outputs 0)) f := by
  obtain ⟨A,ha,hs⟩ := h.prefix_bank C.size le_rfl
  have hr : (C.outputs 0).rank ≤ C.size := by
    cases C.outputs 0 with
    | input i => exact Nat.zero_le _
    | gate g => exact g.isLt
  obtain ⟨f,hf,he⟩ := ha.2 _ hr h.output
  obtain ⟨G,hg,hg'⟩ := (hs.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hf)
    (Nat.add_le_add_left (card_filter_le _ _) _)).exists_circuit
  have hh := card_add_card_compl T
  rw [Fintype.card_fin] at hh
  exact ⟨G,f,hg,by omega,he⟩

end Plan
end QGCT.Quantum.Bridge
