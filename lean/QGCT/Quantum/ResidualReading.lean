module

public import QGCT.Quantum.ResidualFrame

/-!
# A one-bit collision on a promised eight-entry table

Only the eight inputs used in the two-row collision need to
satisfy the promise. No restriction is imposed off those tables.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.Quantum.Switch

variable {β : Type*} [LinearOrder β] {n k : ℕ}
  {π : BitString n → Prop}

def Robust (π : BitString n → Prop) (f : BooleanFunction n) (E : Finset (Fin n)) (k : ℕ) :=
  ∀ i ∈ E, ∀ R : Finset (Fin n), i ∉ R → R.card ≤ k → ∀ z : BitString n,
    ∃ x y : BitString n, π x ∧ π y ∧ Fixed x z R ∧ (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

lemma Robust.mono {f : BooleanFunction n} {E : Finset (Fin n)} (hr : Robust π f E k)
    {l : ℕ} (hl : l ≤ k) : Robust π f E l :=
  fun _ hi _ hn h => hr _ hi _ hn (h.trans hl)

def Table (π : BitString n → Prop) (f : BooleanFunction n) (i j l : Fin n)
    (R : Finset (Fin n)) (z : BitString n) :=
  ∃ w, Fixed w z R ∧ (∀ a b c, π (table i j l w a b c)) ∧
    ∀ a b c, f (table i j l w a b c) = ((a && c) || b)

structure Reading (π : BitString n → Prop) (f : BooleanFunction n) (L : Finset (Fin n)) (r : Fin n → β)
    (A : Fin n → Finset (Fin n)) (z : BitString n) (v : β → BitString n → Bool) : Prop where
  before : ∀ i ∈ L, ∀ g < r i, ∀ x y, π x → π y → Varies x y {i} → Fixed x z (A i \ {i}) → v g x = v g y
  through : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → r i = r j →
    ∀ x y, π x → π y → Varies x y {i,j} → Fixed x z ((A i ∪ A j) \ {i,j}) →
      v (r i) x = v (r i) y → f x = f y

section Pinning

variable {f : BooleanFunction n} {L : Finset (Fin n)} {r : Fin n → β}
    {A : Fin n → Finset (Fin n)} {z : BitString n} {v : β → BitString n → Bool}

theorem Reading.no_test (h : Reading π f L r A z v) {i j l : Fin n}
    (hi : i ∈ L) (hj : j ∈ L) (hl : l ∈ L) (hij : i ≠ j) (he : r i = r j) (ht : r i < r l)
    (hi₁ : i ∉ A l) (hi₂ : l ∉ A i) (hj₁ : j ∉ A l) (hj₂ : l ∉ A j)
    (H : Table π f i j l (pins A i j l) z) : False := by
  let R := pins A i j l
  have hiR : i ∉ R := by simp [R,pins]
  have hjR : j ∉ R := by simp [R,pins]
  have hlR : l ∉ R := by simp [R,pins]
  have hleft : (A i ∪ A j) \ {i,j} ⊆ R := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨mem_union_left _ ha,?_⟩
    have hpl : p ≠ l := fun e => (notMem_union.mpr ⟨hi₂,hj₂⟩) (e ▸ ha)
    simpa [hpl] using hb
  have hright : A l \ {l} ⊆ R := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨mem_union_right _ ha,?_⟩
    simpa [ne_of_mem_of_not_mem ha hi₁,ne_of_mem_of_not_mem ha hj₁] using hb
  obtain ⟨w,hw,hπ,hf⟩ := H
  have hx (a b c) : Fixed (table i j l w a b c) z R := by
    intro p hp
    simp [table,ne_of_mem_of_not_mem hp hiR,ne_of_mem_of_not_mem hp hjR,
      ne_of_mem_of_not_mem hp hlR,hw p hp]
  let code := fun a b => v (r i) (table i j l w a b false)
  have hv (a b c) : v (r i) (table i j l w a b c) = code a b := by
    refine h.before _ hl _ ht _ _ (hπ _ _ _) (hπ _ _ _) ?_ (fun _ hp => hx _ _ _ _ (hright hp))
    intro p hp
    simp [table,show p ≠ l by simpa using hp]
  have test (a b a' b' c : Bool) (he' : code a b = code a' b') :
      ((a && c) || b) = ((a' && c) || b') := by
    rw [← hf,← hf]
    refine h.through _ hi _ hj hij he _ _ (hπ _ _ _) (hπ _ _ _) ?_
      (fun _ hp => hx _ _ _ _ (hleft hp)) (by rw [hv,hv,he'])
    intro p hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    simp [table,hp.1,hp.2]
  have two (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
    cases a <;> cases b <;> cases c <;> decide
  rcases two (code false false) (code true false) (code false true) with hh | hh | hh
  · exact Bool.false_ne_true (test _ _ _ _ true hh)
  · exact Bool.false_ne_true (test _ _ _ _ false hh)
  exact Bool.false_ne_true (test _ _ _ _ false hh)

end Pinning

end QGCT.Quantum.Residual
