module

public import QGCT.Consistency.SignalCost

/-!
# Any finite report followed by coherent SAT witness queries

Only labels attained on a negative input require a charge. For
each such label take one representative positive input per tag.
The negative input has a dark witness row and the chosen positives
for distinct tags have pairwise disjoint supports. Consequently
the sum of squared query counts on these labels controls all
exceptional tags jointly, for every continuation at that tag.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Signals

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Fragment QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

variable {G : Word → BitString k} {tag : BitString r} {t : ℕ}


open QGCT.Sight

variable {α : Type*} {L : Word → α} {q' : α → ℕ}

def Supports (L : Word → α) (n : ℕ) (queries : α → ℕ) :=
  ∀ a : α, ∃ (Z : Type) (_ : Fintype Z) (D : Process (BitString n) Z),
    D.steps ≤ queries a ∧
    ∀ x : Word, x.length = n → L x = a →
      (x ∈ Prefix.sat.language → result D (Relay.row n x) ≤ 1/3) ∧
      (x ∉ Prefix.sat.language → 2/3 ≤ result D (Relay.row n x))

def DarkLabel (L : Word → α) (n : ℕ) (a : α) :=
  ∃ x : Word, x.length = n ∧ x ∉ Prefix.sat.language ∧ L x = a

def lit (L : Word → α) (n r : ℕ) (a : α) :=
  univ.filter fun u : BitString r => ∃ x : Word, (Locks.code u ++ x).length = n ∧
    Locks.code u ++ x ∈ Prefix.sat.language ∧ L (Locks.code u ++ x) = a

theorem Supports.capacity (h : Supports L n q') {a : α} (hd : DarkLabel L n a) (r : ℕ) :
    (lit L n r a).card ≤ 36*(q' a)^2 := by
  obtain ⟨y,hy,hn,he⟩ := hd
  let A := lit L n r a
  have hu (u : ↥A) : ∃ x : Word, (Locks.code u.val ++ x).length = n ∧
      Locks.code u.val ++ x ∈ Prefix.sat.language ∧ L (Locks.code u.val ++ x) = a :=
    (mem_filter.mp u.property).2
  choose x hx hp hf using hu
  obtain ⟨Z,inst,D,ht,hh⟩ := h a
  have off (w) : Relay.row n y w = false :=
    Bool.eq_false_iff.mpr fun h => hn ((Relay.row_iff hy).mpr ⟨w,h⟩)
  have hc := obstruction D (Relay.row n y)
    (fun i : ↥A => Relay.row n (Locks.code i.val ++ x i)) off
    (fun _ _ _ hi hj => Subtype.ext (orthogonal hi hj))
    ((hh _ hy he).2 hn) (fun i => (hh _ (hx i) (hf i)).1 (hp i))
  rw [Fintype.card_coe] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

variable [Fintype α]

def negative (L : Word → α) (n : ℕ) := univ.filter (DarkLabel L n)

def budget (L : Word → α) (n : ℕ) (queries : α → ℕ) :=
  ∑ a ∈ negative L n, 36 * (queries a)^2

def exceptions (L : Word → α) (n r : ℕ) :=
  (negative L n).biUnion (lit L n r)

theorem Supports.count (h : Supports L n q') (r : ℕ) :
    (exceptions L n r).card ≤ budget L n q' :=
  card_biUnion_le.trans (sum_le_sum fun _ ha => h.capacity (mem_filter.mp ha).2 r)

theorem outside (ht : tag ∉ exceptions L n r) {x : Word}
    (hx : InClass tag x) (hl : x.length = n) :
    L x ∉ negative L n ↔ x ∈ Prefix.sat.language := by
  constructor
  · intro hh
    by_contra hn
    exact hh (mem_filter.mpr ⟨mem_univ _,x,hl,hn,rfl⟩)
  intro hp hd
  obtain ⟨z,rfl⟩ := hx
  exact ht (mem_biUnion.mpr ⟨_,hd,mem_filter.mpr ⟨mem_univ _,z,hl,hp,rfl⟩⟩)

theorem Supports.recover (h : Supports L n q') (r : ℕ) :
    ∃ (H : α → Bool) (E : Finset (BitString r)), E.card ≤ budget L n q' ∧
      (∀ y : Word, y.length = n → y ∉ Prefix.sat.language → H (L y) = false) ∧
      ∀ u ∉ E, Decodes (H ∘ L) n false (Locks.code u) := by
  refine ⟨fun a => decide (a ∉ negative L n),exceptions L n r,h.count r,?_,?_⟩
  · intro y hl hn
    exact decide_eq_false (fun hm => hm (mem_filter.mpr ⟨mem_univ _,y,hl,hn,rfl⟩))
  intro u hu x hx
  simp only [Function.comp_apply,Bool.not_eq_false,decide_eq_true_eq]
  exact outside hu ⟨x,rfl⟩ hx

theorem budget_le (L : Word → α) (n t : ℕ) :
    budget L n (fun _ => t) ≤ Fintype.card α * (36*t^2) := by
  rw [budget,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

omit [Fintype α] in
theorem Supports.mono (h : Supports L n q') {q₁ : α → ℕ} (hle : ∀ a, q' a ≤ q₁ a) :
    Supports L n q₁ := by
  intro a
  obtain ⟨Z,inst,D,ht,hh⟩ := h a
  exact ⟨Z,inst,D,ht.trans (hle a),hh⟩

end QGCT.Consistency.Signals
