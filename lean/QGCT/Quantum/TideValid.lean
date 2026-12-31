module

public import QGCT.Quantum.TideCopy

/-!
# Four payments for setting one comparator control
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


namespace PairedCut

variable {J : Finset (D.PairedCut k e)} {a b : D.PairedCut k e}

variable (a)

def old := a.pins ∪ D.context a.tail

def Test (x : BitString n) :=
  π x ∧ Fixed x D.z a.old ∧ x a.mate = a.bit ∧ sig C a.outer x = x a.pivot

lemma present : D.Present a.Test a.gains := by
  intro x hx
  refine ⟨hx.1,?_⟩
  intro g hg
  by_cases he : g = a.tail
  · subst g
    exact fun _ h => hx.2.1 _ (mem_union_right _ h)
  have h : g ∈ a.region := by
    apply mem_union_right
    simp [gains,he] at hg
    simpa [ends] using hg
  exact screenPins_gate (show Fixed x D.z a.pins from
    fun _ h => hx.2.1 _ (mem_union_left _ h)) h

lemma gains_sub : a.gains ⊆ a.cover := by
  intro g hg
  by_cases he : g = a.tail
  · exact mem_insert.mpr (Or.inl he)
  have h : g ∈ a.ends := by
    simp [gains,he] at hg
    simpa [ends] using hg
  exact a.subcover (mem_union_right _ h)

lemma valid (hg : g ∈ a.gains) : D.SavesAt a.Test g := by
  have h₁ := a.left.forced_at a.present (by simp [gains])
    (fun _ h => h.2.2.1)
  simp only [gains,mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact ⟨.pass (.lit (.input a.pivot) true),.relay (Wire.input a.pivot : Wire n C.size),singleton_subset_iff.mpr ((mem_filter.mp a.main.left).2),
      fun _ h => h.2.2.2⟩
  · exact h₁.saves D
  · exact a.right.simplify a.present (by simp [gains]) ⟨a.bit,fun _ h => h.2.2.1⟩
  obtain ⟨r,w,hr⟩ := a.bind
  exact hr.simplify a.present (by simp [gains]) h₁

lemma old_fee (hb : D.Bound K) : a.old.card ≤ (e+2)*(k*K)+(e+3)*K+K :=
  (card_union_le _ _).trans (Nat.add_le_add (a.fee hb) (hb _))

lemma old_free : Disjoint a.old D.active := disjoint_union_left.mpr ⟨a.free,D.free _⟩

lemma old_allowed (ha : D.aligned) : a.old ⊆ A :=
  union_subset (screenPins_allowed ha) (ha _)

end PairedCut

end QGCT.Quantum.Residual.Frame
