module

public import QGCT.Gap.Allocation

/-!
# Charging auxiliary gates to a common pair

A three-way disjunction cannot first appear without a witness among
the operands of its producing gate. Every collection of triples
witnessed by a single wire has a common pair. These facts apply to AND,
OR, NOT and constants without any monotonicity assumption on the circuit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {T U : Triple n} {x y : BooleanFunction n}

def blank (n : ℕ) : BitString n := fun _ => false
def full (n : ℕ) : BitString n := fun _ => true
def outside (T : Triple n) : BitString n := fun i => decide (i ∉ T.val)

@[simp] theorem target_blank (T : Triple n) : target T (blank n) = false := by
  simp [target,clause,blank]

@[simp] theorem target_full (T : Triple n) : target T (full n) = true := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.val.card by rw [T.property]; decide)
  exact decide_eq_true ⟨i,hi,rfl⟩

@[simp] theorem target_outside (T : Triple n) : target T (outside T) = false := by
  simp [target,clause,outside]

theorem target_other (h : T ≠ U) : target T (outside U) = true := by
  have hn : ¬ T.val ⊆ U.val :=
    fun hs => h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [U.property,T.property])))
  rw [Finset.subset_iff] at hn
  push Not at hn
  obtain ⟨i,hi,hu⟩ := hn
  exact decide_eq_true ⟨i,hi,decide_eq_true hu⟩

def Broad (T : Triple n) (x : BooleanFunction n) : Prop :=
  x (blank n) = false ∧ 2 ≤ (singletons x).card ∧ singletons x ⊆ T.val

def Tall (T : Triple n) (x : BooleanFunction n) : Prop :=
  (∀ s, target T s = true → x s = true) ∧ x (outside T) = false

def Flipped (T : Triple n) (x : BooleanFunction n) : Prop :=
  x = fun s => !(target T s)

def Witnesses (T : Triple n) (x : BooleanFunction n) : Prop :=
  Broad T x ∨ Tall T x ∨ Flipped T x

theorem Tall.subset (h : Tall T x) : T.val ⊆ singletons x := by
  intro i hi
  exact singletons_mem.mpr (h.1 _ (singletons_mem.mp (by rw [target_singletons]; exact hi)))

theorem Tall.broad (h : Tall T x) (hu : Broad U x) : T = U :=
  Subtype.ext (eq_of_subset_of_card_le (h.subset.trans hu.2.2)
    (by rw [U.property,T.property]))

theorem Tall.unique (h : Tall T x) (hu : Tall U x) : T = U := by
  by_contra he
  exact Bool.noConfusion (hu.2.symm.trans (h.1 _ (target_other he)))

theorem Flipped.not_broad (h : Flipped T x) (hu : Broad U x) : False := by
  have hs := hu.1
  rw [h] at hs
  simp at hs

theorem Flipped.not_tall (h : Flipped T x) (hu : Tall U x) : False := by
  have hs := hu.1 _ (target_full U)
  rw [h] at hs
  simp at hs

theorem Flipped.unique (h : Flipped T x) (hu : Flipped U x) : T = U := by
  apply target_injective
  funext s
  simpa using congrFun (h.symm.trans hu) s

theorem Tall.only (h : Tall T x) (hu : Witnesses U x) : T = U := by
  rcases hu with hu | hu | hu
  · exact h.broad hu
  · exact h.unique hu
  · exact (hu.not_tall h).elim

theorem Flipped.only (h : Flipped T x) (hu : Witnesses U x) : T = U := by
  rcases hu with hu | hu | hu
  · exact (h.not_broad hu).elim
  · exact (h.not_tall hu).elim
  · exact h.unique hu

theorem Broad.common (h : Broad T x) (hu : Witnesses U x) : singletons x ⊆ U.val := by
  rcases hu with hu | hu | hu
  · exact hu.2.2
  · rw [hu.broad h]
    exact h.2.2
  · exact (hu.not_broad h).elim

theorem common_pair (h : Witnesses T x) : ∃ D : Pair n, ∀ U, Witnesses U x → Hit U D := by
  rcases h with h | h
  · obtain ⟨D,hd,he⟩ := exists_subset_card_eq h.2.1
    exact ⟨⟨D,he⟩,fun _ hu => hd.trans (h.common hu)⟩
  obtain ⟨D,hd,he⟩ := exists_subset_card_eq (show 2 ≤ T.val.card by rw [T.property]; decide)
  refine ⟨⟨D,he⟩, fun U hu => ?_⟩
  have hm : T = U := h.elim (fun ht => ht.only hu) (fun ht => ht.only hu)
  subst U
  exact hd

theorem target_witnesses (T : Triple n) : Witnesses T (target T) :=
  Or.inr (Or.inl ⟨fun _ h => h,target_outside T⟩)

theorem target_unique (h : Witnesses T (target U)) : T = U :=
  (Tall.only (T := U) (x := target U) ⟨fun _ h => h,target_outside U⟩ h).symm

theorem no_input_witness (T : Triple n) (hx : x ∈ inputs n) : ¬ Witnesses T x := by
  obtain ⟨i,rfl⟩ := hx
  have he : singletons (fun x : BitString n => x i) = {i} := by ext; simp [spike,eq_comm]
  rintro (h | h | h)
  · have hu : 2 ≤ (singletons (fun x : BitString n => x i)).card := h.2.1
    rw [he,card_singleton] at hu
    omega
  · have hu : T.val.card ≤ (singletons (fun x : BitString n => x i)).card :=
      card_le_card h.subset
    rw [he,card_singleton,T.property] at hu
    omega
  · have hu := congrFun h (blank n)
    simp [blank] at hu

theorem or_witness (he : joinBit x y = target T) : Witnesses T x ∨ Witnesses T y := by
  have hs := congrArg singletons he
  have hu : singletons (joinBit x y) = singletons x ∪ singletons y := by
    ext i
    simp [joinBit]
  rw [hu,target_singletons] at hs
  have h₀ := congrFun he (blank n)
  simp only [joinBit,target_blank,Bool.or_eq_false_iff] at h₀
  by_cases hl : 2 ≤ (singletons x).card
  · exact Or.inl (Or.inl ⟨h₀.1,hl,by rw [← hs]; exact subset_union_left⟩)
  have hcard := card_union_le (singletons x) (singletons y)
  rw [hs,T.property] at hcard
  exact Or.inr (Or.inl ⟨h₀.2,by omega,by rw [← hs]; exact subset_union_right⟩)

theorem and_witness (he : meetBit x y = target T) : Witnesses T x ∨ Witnesses T y := by
  have hl (s) (h : target T s = true) : x s = true ∧ y s = true :=
    Bool.and_eq_true_iff.mp ((congrFun he s).trans h)
  have hm := congrFun he (outside T)
  rw [target_outside] at hm
  cases hx : x (outside T) with
  | false => exact Or.inl (Or.inr (Or.inl ⟨fun s h => (hl s h).1,hx⟩))
  | true =>
    exact Or.inr (Or.inr (Or.inl ⟨fun s h => (hl s h).2,
      by simpa [meetBit,hx] using hm⟩))

/-- Producing a target cannot create the first witness for it. -/
theorem producer_witness (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (he : applyGate o v = target T) : ∃ i, Witnesses T (v i) := by
  cases o with
  | const b =>
    have h₀ : b = target T (blank n) := congrFun he _
    have h₁ : b = target T (full n) := congrFun he _
    rw [target_blank] at h₀
    rw [target_full] at h₁
    exact False.elim (Bool.false_ne_true (h₀.symm.trans h₁))
  | not =>
    refine ⟨0,Or.inr (Or.inr ?_)⟩
    unfold Flipped
    rw [← he]
    funext s
    change v 0 s = !(!v 0 s)
    simp
  | and =>
    rcases and_witness (x := v 0) (y := v 1) he with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  | or =>
    rcases or_witness (x := v 0) (y := v 1) he with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

end QGCT.Gap.Cover
