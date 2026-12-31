module

public import QGCT.Gap.FoldSaving

/-!
# Multicoloring by a multiset of stable sets

A coloring with N colors and multiplicity d is a multiset of N
stable sets in which each vertex occurs at least d times. Colors
may be empty or repeated.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {α V : Type} {G : V → V → Prop} {N d : ℕ}

def mass (w : α → ℕ) (A : Multiset α) := (A.map w).sum

@[simp] theorem mass_empty (w : α → ℕ) : mass w 0 = 0 := by simp [mass]

@[simp] theorem mass_single (w : α → ℕ) (a : α) : mass w {a} = w a := by simp [mass]

@[simp] theorem mass_add (w : α → ℕ) (A B : Multiset α) :
    mass w (A+B) = mass w A + mass w B := by simp [mass]

@[simp] theorem mass_smul (w : α → ℕ) (A : Multiset α) (N : ℕ) :
    mass w (N • A) = N*mass w A := by
  simp only [mass,Multiset.map_nsmul,Multiset.sum_nsmul,smul_eq_mul]

theorem mass_mono (w : α → ℕ) : Monotone (mass w) := by
  intro A B h
  obtain ⟨C,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mass_add]
  exact Nat.le_add_right _ _

theorem mass_compare (A : Multiset α) {w v : α → ℕ} (h : ∀ a ∈ A, w a ≤ v a) :
    mass w A ≤ mass v A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    rw [← Multiset.singleton_add,mass_add,mass_add,mass_single,mass_single]
    exact Nat.add_le_add (h _ (Multiset.mem_cons_self _ _))
      (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))

theorem take_card (A : Multiset α) (h : N ≤ A.card) : ∃ B ≤ A, B.card = N := by
  induction A using Multiset.induction_on generalizing N with
  | empty =>
    rw [Multiset.card_zero] at h
    exact ⟨_,le_rfl,by rw [Multiset.card_zero]; omega⟩
  | cons a A ih =>
    cases N with
    | zero => exact ⟨0,Multiset.zero_le _,rfl⟩
    | succ N =>
      rw [Multiset.card_cons] at h
      obtain ⟨B,hb,he⟩ := ih (Nat.le_of_succ_le_succ h)
      exact ⟨a ::ₘ B,Multiset.cons_le_cons _ hb,by rw [Multiset.card_cons,he]⟩

def present (v : V) (A : Set V) := if v ∈ A then 1 else 0
def absent (v : V) (A : Set V) := if v ∈ A then 0 else 1

def Stable (G : V → V → Prop) (A : Set V) : Prop := ∀ u ∈ A, ∀ v ∈ A, ¬G u v

def Valid (G : V → V → Prop) (A : Multiset (Set V)) : Prop := ∀ I ∈ A, Stable G I

def Coloring (G : V → V → Prop) (N d : ℕ) : Prop :=
  ∃ A : Multiset (Set V), A.card = N ∧ Valid G A ∧ ∀ v, d ≤ mass (present v) A

theorem total (v : V) (A : Multiset (Set V)) :
    mass (present v) A + mass (absent v) A = A.card := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons I A ih =>
    rw [← Multiset.singleton_add,mass_add,mass_add,mass_single,mass_single,add_add_add_comm,
      ih,Multiset.card_add,Multiset.card_singleton]
    unfold present absent
    split <;> omega

@[simp] theorem valid_nil (G : V → V → Prop) : Valid G 0 := by simp [Valid]

@[simp] theorem valid_single {I : Set V} : Valid G {I} ↔ Stable G I := by
  simp [Valid]

@[simp] theorem valid_add {A B : Multiset (Set V)} : Valid G (A+B) ↔ Valid G A ∧ Valid G B := by
  simp [Valid,or_imp,forall_and]

theorem Coloring.size [Nonempty V] (h : Coloring G N d) : d ≤ N := by
  obtain ⟨A,rfl,_,hc⟩ := h
  obtain ⟨v⟩ := ‹Nonempty V›
  have := total v A
  have := hc v
  omega

end QGCT.Gap.Slices.Colors
