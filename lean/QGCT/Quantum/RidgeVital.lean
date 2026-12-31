module

public import QGCT.Quantum.RidgeTwin

/-!
# A selected label cannot be hidden by fixing seven others
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h u v : Fin C.size} {b c : Bool}
    {Y H : Finset (Fin C.size)} {S T : Finset (Fin n)} {d e : ℕ} {U : Finset (Fin C.size)}
    {α : Fin n}

open scoped Classical

lemma Holds.extend {α : BitString n → Prop} (h : D.Holds P T b d α) (hs : T ⊆ S) :
    D.Holds P S b d α := by
  obtain ⟨R,hr,hc,hu⟩ := h
  exact ⟨R,hr,hc,fun x px hR hS => hu _ px hR (fun _ h => hS _ (hs h))⟩

/-- One direct reader and the unique exit of the other cannot both
become constants on a small subcube avoiding the selected coordinate. -/
lemma Regular.vital (a : D.Regular k (8*P) X Y) (hp : D.Bound P)
    (hk : 100 ≤ k) (hP : 1 ≤ P) (hh : D.heavy k ⊆ Y)
    (hi : i ∈ D.selected k X Y) (hr : D.Twins i g h) (hu : u ∈ D.exits h)
    (hs : S ⊆ D.active) (hc : S.card ≤ 7) (hn : i ∉ S)
    (hf : D.FixedAt (8*P) S b 3 (.gate g) b)
    (he : D.FixedAt (8*P) S b d (.gate u) c) (hd : d ≤ 36) : False := by
  let X₀ := ({i} : Finset _)
  let U := ({h} : Finset _)
  let H := ({g,u} : Finset _)
  let Q := D.screenPins X₀ U H
  have hm : D.marks X₀ ⊆ U ∪ H := by
    simp only [marks,X₀,singleton_biUnion,a.twins hi hr]
    exact insert_subset (mem_union_right _ (mem_insert_self _ _))
      (singleton_subset_iff.mpr (mem_union_left _ (mem_singleton_self _)))
  have hh' : ∀ v ∈ U, D.exits v ⊆ U ∪ H := by
    intro v hv
    rw [mem_singleton.mp hv,a.only_exit hi hr.swap hu]
    exact singleton_subset_iff.mpr (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
  have hq : Q.card ≤ 2*(k*P)+2*P := by
    have h₁ : ∀ j ∈ X₀, D.expense (.input j) ≤ k :=
      fun j hj => (mem_singleton.mp hj).symm ▸ affordable hi
    have h₂ : ∀ v ∈ U, D.expense (.gate v) ≤ k :=
      fun v hv => (mem_singleton.mp hv).symm ▸ selected_cheap hh hi hr.second
    have hw : H.card ≤ 2 := card_le_two
    exact (screenPins_card (H:=H) hp h₁ h₂).trans (by
      rw [show X₀.card = 1 from card_singleton _,show U.card = 1 from card_singleton _]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _)
  obtain ⟨R,hR,hc',hv⟩ := Holds.join hf he
  have hQ : Disjoint (Q ∪ R) D.active := disjoint_union_left.mpr
    ⟨D.screenPins_free _ _ _,disjoint_left.mpr fun _ h => (mem_sdiff.mp (hR h)).2⟩
  have hne : i ∉ (Q ∪ R) ∪ S := notMem_union.mpr
    ⟨disjoint_right.mp hQ (active_selected hi),hn⟩
  have hcap : ((Q ∪ R) ∪ S).card ≤ k*(8*P)+1 := by
    have h₁ := hc'.trans (Nat.mul_le_mul_right _ (show 3+d ≤ 39 by omega))
    have h₂ := Nat.mul_le_mul_right P hk
    have h₃ := card_union_le Q R
    rw [show k*(8*P) = 8*(k*P) by ring]
    exact (card_union_le _ _).trans (by omega)
  let z := fun i => if i ∈ S then b else D.z i
  obtain ⟨x,y,px,py,hx,hv',hne'⟩ := a.vary _ hi _ hne hcap z
  have hx' : Fixed x D.z (Q ∪ R) := fun j hj =>
    (hx _ (mem_union_left _ hj)).trans
      (ite_eq_right (fun h => disjoint_left.mp hQ hj (hs h)))
  have hy' : Fixed y D.z (Q ∪ R) := fun j hj =>
    (hv' _ (notMem_singleton.mpr (ne_of_mem_of_not_mem hj
      (disjoint_right.mp hQ (active_selected hi))))).symm.trans (hx' _ hj)
  have hxS : Fixed x (fun _ => b) S := fun j hj =>
    (hx _ (mem_union_right _ hj)).trans (ite_eq_left hj)
  have hyS : Fixed y (fun _ => b) S := fun j hj =>
    (hv' _ (notMem_singleton.mpr (ne_of_mem_of_not_mem hj hn))).symm.trans (hxS _ hj)
  obtain ⟨h₁,h₂⟩ := hv _ px (fun _ h => hx' _ (mem_union_right _ h)) hxS
  obtain ⟨h₃,h₄⟩ := hv _ py (fun _ h => hy' _ (mem_union_right _ h)) hyS
  refine hne' (screened (singleton_subset_iff.mpr (active_selected hi)) hm hh' px py hv'
    (fun _ h => hx' _ (mem_union_left _ h)) ?_ D.keep ?_)
  · intro v hv
    rcases mem_insert.mp hv with rfl|e
    · exact h₁.trans h₃.symm
    rw [mem_singleton.mp e]
    exact h₂.trans h₄.symm
  exact notMem_singleton.mpr (safe_reader hi hr.second).clear.out.symm

end QGCT.Quantum.Residual.Frame
