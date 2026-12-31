module

public import QGCT.Gap.ColorEssential

/-!
# A finite primal and dual certificate for the fractional coloring number

A b-fold coloring with a colors is tight when nonnegative integer
vertex weights of total mass a give every stable set weight at
most b. The averaging lemma also holds with weights supported on
an arbitrary subset.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V : Type} {G : V → V → Prop} {a b N d : ℕ}

theorem Valid.scale {A : Multiset (Set V)} (h : Valid G A) (N : ℕ) : Valid G (N • A) := by
  induction N with
  | zero => simp
  | succ N ih => rw [succ_nsmul]; exact valid_add.mpr ⟨ih,h⟩

theorem Coloring.scale (h : Coloring G N d) (s : ℕ) : Coloring G (s*N) (s*d) := by
  obtain ⟨A,rfl,ha,hc⟩ := h
  exact ⟨s • A,by simp,ha.scale s,fun v => by rw [mass_smul]; exact Nat.mul_le_mul_left _ (hc v)⟩

theorem mass_map {α β : Type} (f : α → β) (w : β → ℕ) (A : Multiset α) :
    mass w (A.map f) = mass (w ∘ f) A := by simp [mass]

theorem mass_bound (w : V → ℕ) (A : Multiset V) (h : ∀ v ∈ A, w v ≤ b) :
    mass w A ≤ A.card*b := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons v A ih =>
    have hh := h _ (Multiset.mem_cons_self _ _)
    specialize ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.card_cons,Nat.succ_mul,← Multiset.singleton_add,mass_add,mass_single]
    omega

variable [Fintype V]

def weight (w : V → ℕ) (A : Set V) := ∑ v, w v * present v A

theorem inc_sum (w : V → ℕ) (A : Multiset (Set V)) :
    mass (weight w) A = ∑ v, w v * mass (present v) A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons J A ih =>
    rw [← Multiset.singleton_add,mass_add,mass_single,ih,weight,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [mass_add,mass_single,mul_add]

theorem Coloring.bound (h : Coloring G N d) (w : V → ℕ)
    (hs : ∀ A, Stable G A → weight w A ≤ b) : (∑ v, w v)*d ≤ N*b := by
  obtain ⟨A,rfl,hv,hc⟩ := h
  refine le_trans ?_ (mass_bound (weight w) A (fun I hi => hs I (hv I hi)))
  rw [inc_sum,Finset.sum_mul]
  exact Finset.sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (hc v))

structure Ratio (G : V → V → Prop) (a b : ℕ) where
  positive : 0 < b
  order : b ≤ a
  reduced : Nat.Coprime a b
  color : Coloring G a b
  w : V → ℕ
  total : ∑ v, w v = a
  stable : ∀ A, Stable G A → weight w A ≤ b

theorem Ratio.bound (R : Ratio G a b) (h : Coloring G N d) : a*d ≤ N*b := by
  have hh := h.bound R.w R.stable
  rwa [R.total] at hh

theorem weight_union (w : V → ℕ) (A B : Set V) (h : Disjoint A B) :
    weight w (A ∪ B) = weight w A + weight w B := by
  simp only [weight,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases he : v ∈ A
  · simp [present,he,Set.disjoint_left.mp h he]
  simp [present,he]

theorem weight_mono (w : V → ℕ) : Monotone (weight w) := by
  intro A B h
  apply Finset.sum_le_sum
  intro v _
  by_cases he : v ∈ A
  · simp [present,he,h he]
  simp [present,he]

end QGCT.Gap.Slices.Colors
