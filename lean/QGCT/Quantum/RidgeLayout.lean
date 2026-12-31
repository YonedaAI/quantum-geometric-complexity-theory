module

public import QGCT.Quantum.RidgeRoots

/-!
# Classification by internal in-degree
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {Y : Finset (Fin C.size)} {e : ℕ}
    {f : Form (Wire n C.size)} {U V : Finset (Fin C.size)} {s : Fin C.size}

open scoped Classical

namespace Five

variable (a : D.Five k P X Y U V)

include a

/-- Zero or one gate with two internal predecessors. In the latter
case there are two first merges and one arm. -/
lemma layout :
    (∃ q ∈ V, (D.contacts V q).card = 0 ∧
      ∀ g ∈ V, g ≠ q → (D.contacts V g).card = 1) ∨
    ∃ q u s v, V = {q,u,s,v} ∧ q ≠ u ∧ q ≠ s ∧ q ≠ v ∧ u ≠ s ∧ u ≠ v ∧ s ≠ v ∧
      (D.contacts V q).card = 0 ∧ (D.contacts V u).card = 0 ∧
      (D.contacts V s).card = 1 ∧ (D.contacts V v).card = 2 := by
  let f := fun g => (D.contacts V g).card
  have hs : ∑ g ∈ V, f g = 3 := a.three
  by_cases h : ∃ v ∈ V, f v = 2
  · obtain ⟨v,hv,he⟩ := h
    rw [← add_sum_erase _ _ hv,he] at hs
    have h₁ : (V.erase v).card = 3 := by rw [card_erase_of_mem hv,a.four]
    have h₂ : ∃ s ∈ V.erase v, 0 < f s := by
      by_contra! hn
      have h₃ := sum_eq_zero (s:=V.erase v) (f:=f) (fun _ hg => Nat.eq_zero_of_le_zero (hn _ hg))
      omega
    obtain ⟨s,hs',hp⟩ := h₂
    rw [← add_sum_erase _ _ hs'] at hs
    obtain ⟨q,u,ne,he'⟩ := card_eq_two.mp (show ((V.erase v).erase s).card = 2 by
      rw [card_erase_of_mem hs',h₁])
    rw [he',sum_insert (by simp [ne]),sum_singleton] at hs
    have hq : q ∈ (V.erase v).erase s := by simp [he']
    have hu : u ∈ (V.erase v).erase s := by simp [he']
    obtain ⟨hq,hq'⟩ := mem_erase.mp hq
    obtain ⟨hu,hu'⟩ := mem_erase.mp hu
    have eq : V = {q,u,s,v} := by
      have ha := congrArg (insert v) (congrArg (insert s) he')
      rw [insert_erase hs',insert_erase hv] at ha
      rw [ha]
      ext g
      simp only [mem_insert,mem_singleton]
      tauto
    right
    refine ⟨_,_,_,_,eq,ne,hq,(mem_erase.mp hq').1,hu,(mem_erase.mp hu').1,
      (mem_erase.mp hs').1,?_,?_,?_,he⟩
    · exact show f q = 0 by omega
    · exact show f u = 0 by omega
    exact show f s = 1 by omega
  obtain ⟨q,hq,hq'⟩ := a.starts
  left
  refine ⟨q,hq,hq',?_⟩
  intro g hg hn
  have hg' := mem_erase.mpr ⟨hn,hg⟩
  have hf (v) (hv : v ∈ V) : f v ≤ 1 := by
    have h₁ : f v ≠ 2 := fun e => h ⟨_,hv,e⟩
    have h₂ : f v ≤ 2 := by unfold f;have := a.filled _ hv;omega
    omega
  have h₁ : (∑ v ∈ (V.erase q).erase g, f v) ≤ 2 := by
    have he := sum_le_sum (s:=(V.erase q).erase g) fun v hv =>
      hf v (mem_erase.mp (mem_erase.mp hv).2).2
    simpa [card_erase_of_mem hg',card_erase_of_mem hq,a.four] using he
  rw [← add_sum_erase _ _ hq,← add_sum_erase _ _ hg'] at hs
  have : f q = 0 := hq'
  have := hf _ hg
  exact show f g = 1 by omega

end Five

end QGCT.Quantum.Residual.Frame
