module

public import QGCT.Quantum.ResidualPolarity

/-!
# Interchanging two labels under their full outgoing guards
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

def SwapTest (D : Frame C A π) (k : ℕ) : Prop :=
  ∀ i ∈ D.active, ∀ j ∈ D.active, i ≠ j →
    D.expense (.input i) ≤ k → D.expense (.input j) ≤ k →
    ∃ x y, π x ∧ π y ∧ Varies x y {i,j} ∧ (∀ r ∈ ({i,j} : Finset _), Fixed x D.z (D.locks r)) ∧
      x i = y j ∧ x j = y i ∧ sig C D.out x ≠ sig C D.out y

lemma Rules.not_parallel (a : D.Rules P X Y) (ht : D.SwapTest k)
    (hi : i ∈ D.selected k X Y) (hj : j ∈ D.selected k X Y) (hn : i ≠ j)
    (hx : D.Twins i g h) (hy : D.Twins j g q) : h ≠ q := by
  rintro rfl
  obtain ⟨x,y,px,py,hv,h₁,hi',hj',he⟩ := ht _ (active_selected hi) _ (active_selected hj) hn
    (affordable hi) (affordable hj)
  obtain ⟨l,hl,r,hr,_,hp,hq,hh⟩ := D.earliestOn px py
    (insert_subset (active_selected hi) (singleton_subset_iff.mpr (active_selected hj)))
    hv h₁ D.keep he
  have hm : r ∈ ({g,h} : Finset _) := by
    rcases mem_insert.mp hl with rfl|e
    · rwa [← a.twins hi hx]
    rw [← a.twins hj hy,← mem_singleton.mp e]
    exact hr
  have hr₁ : r ∈ D.readers (.input i) := by rw [a.twins hi hx];exact hm
  have hr₂ : r ∈ D.readers (.input j) := by rw [a.twins hj hy];exact hm
  obtain ⟨b,hs⟩ := a.two (safe_reader hi hr₁).clear.mass hr₁ hr₂
    (fun h => hn (Wire.input.inj h.symm))
  apply hh
  have e (u : BitString n) (pu : π u) (hu : Fixed u D.z (D.context r)) :
      sig C r u = operation b (u i) (u j) := by
    have h := D.explain _ (safe_reader hi hr₁).live _ pu hu
    rcases hs with hs|hs
    · rw [hs,merge_eval] at h
      exact h.symm
    rw [hs,merge_eval,merge_comm] at h
    exact h.symm
  rw [e x px hp,e y py hq,hi',hj',merge_comm]

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Shield

theorem swaps {m : ℕ} {G : Circuit signature (m*m) 1}
    (F : Frame G (arcInputs m) (fun _ => True)) (hb : F.Bound P)
    (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (hm : 12*(k*P)+30 ≤ m) : F.SwapTest k := by
  intro i hi j hj hn h₁ h₂
  let R := F.locks i ∪ F.locks j
  have hr : R.card ≤ 2*(k*P) :=
    (card_union_le _ _).trans (by
      have := F.lock_cost hb h₁
      have := F.lock_cost hb h₂
      omega)
  have hfree : Disjoint R F.active := disjoint_union_left.mpr ⟨F.locked_free _,F.locked_free _⟩
  have hmore : 2*(k*P)+8*m+1 < (arcInputs m).card :=
    (panel_size (d:=2*(k*P)) (t:=0) (B:=(∅ : Finset (Fin m))) (by simp) (by omega)).trans_le
      (card_le_card (eligible_sub _))
  obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
    (show (R ∪ Scope.near {i,j}).card < (arcInputs m).card by
      have := card_union_le R (Scope.near {i,j})
      have := near_pair i j
      omega)
  obtain ⟨hlr,ho⟩ := notMem_union.mp hl'
  obtain ⟨u,hu,ht⟩ := Shield.test (F.sub hi) (F.sub hj) hl hn ho R F.z
    (by have := vertices_card R;omega)
  have hri := disjoint_right.mp hfree hi
  have hrj := disjoint_right.mp hfree hj
  refine ⟨table i j l u false true false,table i j l u true false false,trivial,trivial,?_,?_,?_,?_,
    F.out_change hc (by rw [ht,ht];decide)⟩
  · intro p hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    simp [table,hp.1,hp.2]
  · intro r h p hp
    have hpr : p ∈ R := by
      rcases mem_insert.mp h with rfl|e
      · exact mem_union_left _ hp
      exact mem_union_right _ (mem_singleton.mp e ▸ hp)
    simp [table,ne_of_mem_of_not_mem hpr hri,ne_of_mem_of_not_mem hpr hrj,
      ne_of_mem_of_not_mem hpr hlr,hu p hpr]
  · simp [table,hn.symm]
  simp [table,hn.symm]

end Frame

end QGCT.Quantum.Residual
