module

public import QGCT.Quantum.BranchChamber

/-!
# Disjoint choices of shared readers with protected transmission sites
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q u v : Fin C.size}
    {p : Wire n C.size} {b : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {f : Form (Wire n C.size)} {V : Finset (Fin C.size)} {X' : Finset (Fin n)} {r : Fin C.size}
    {Y' : Finset (Fin C.size)} {z' : BitString n}

open scoped Classical

/-- Each retained label has one designated reader outside the region
to be edited. Two retained labels may not designate the same reader. -/
def Shelter (D : Frame C A π) (k : ℕ) (T : Finset (Fin n))
    (Y V : Finset (Fin C.size)) : Prop :=
  ∀ i ∈ T, i ∈ D.active ∧ D.expense (.input i) ≤ k ∧
    ∃ g ∈ V, (∃ b p, D.Pair g b (.input i) p) ∧
      D.readers (.input i) ⊆ insert g Y ∧
      ∀ j ∈ T, g ∈ D.readers (.input j) → j = i

lemma Shelter.enclosed (a : D.Shelter k T Y V) (hi : i ∈ T) :
    D.readers (.input i) ⊆ Y ∪ V := by
  obtain ⟨_,_,g,hg,_,h,_⟩ := a i hi
  exact h.trans (insert_subset (mem_union_right _ hg) subset_union_left)

/-- Retire X, lighten Y, and reserve the distinct readers V of the
unassigned labels T for a stronger promise in the next step. -/
structure Cluster (D : Frame C A π) (k P : ℕ) (X T : Finset (Fin n))
    (Y V : Finset (Fin C.size)) (z : BitString n) : Prop where
  active : X ⊆ D.active
  shelter : D.Shelter k T Y V
  apart : Disjoint X T
  clear : Disjoint Y V
  charge : Y ⊆ D.mass
  paired : X.card = T.card
  cost : Y.card = 3*T.card
  reserve : V.card = T.card
  edits : ∀ g ∈ Y, ∃ R Q f, D.Edit P X Y ∅ Y z g R Q f ∧
    f.deps ⊆ (D.form g).deps ∧ ∀ i ∈ T, Wire.input i ∉ f.deps

namespace Cluster

variable {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}
    (a : D.Cluster k P X T Y V z) (b' : D.Cluster k P X' T' Y' V' z')

include a b'

lemma merge_protected (hd : Disjoint (Y ∪ V) (Y' ∪ V')) (hi : i ∈ T) :
    i ∈ D.active ∧ D.expense (.input i) ≤ k ∧
    ∃ g ∈ V ∪ V', (∃ b p, D.Pair g b (.input i) p) ∧
      D.readers (.input i) ⊆ insert g (Y ∪ Y') ∧
      ∀ j ∈ T ∪ T', g ∈ D.readers (.input j) → j = i := by
  obtain ⟨ha,hc,g,hg,hp,hr,he⟩ := a.shelter _ hi
  refine ⟨ha,hc,g,mem_union_left _ hg,hp,hr.trans (insert_subset_insert g subset_union_left),?_⟩
  intro j hj h
  rcases mem_union.mp hj with hu|hu
  · exact he _ hu h
  exact (disjoint_left.mp hd (mem_union_right _ hg) (b'.shelter.enclosed hu h)).elim

lemma merge_edits (hd : Disjoint (Y ∪ V) (Y' ∪ V')) (hx : Fixed y z X) (hg : g ∈ Y) :
    ∃ R Q f, D.Edit P (X ∪ X') (Y ∪ Y') ∅ (Y ∪ Y') y g R Q f ∧
      f.deps ⊆ (D.form g).deps ∧ ∀ i ∈ T ∪ T', Wire.input i ∉ f.deps := by
  obtain ⟨R,Q,f,⟨hr,hc,hq,ht,ho,hl,hp,hv⟩,hs,hn⟩ := a.edits _ hg
  refine ⟨R,Q,f,⟨hr,hc,hq.trans subset_union_left,ht,ho,fun _ => hl hg,?_,
    fun x px e u => hv x px e (fun i hi => (u _ hi).trans (hx i (hq hi)))⟩,hs,?_⟩
  · intro q hu
    obtain ⟨he,hl,hn,r,hr,hh⟩ := hp _ hu
    exact ⟨he,hl,hn,r,mem_union_left _ hr,hh⟩
  intro i hi h
  rcases mem_union.mp hi with hu|hu
  · exact hn _ hu h
  exact disjoint_left.mp hd (mem_union_left _ hg)
    (b'.shelter.enclosed hu (mem_filter.mpr ⟨D.mass_live (a.charge hg),hs h⟩))

theorem combine (hx : Disjoint (X ∪ T) (X' ∪ T')) (hd : Disjoint (Y ∪ V) (Y' ∪ V')) :
    ∃ v, D.Cluster k P (X ∪ X') (T ∪ T') (Y ∪ Y') (V ∪ V') v := by
  let v := fun i => if i ∈ X then z i else z' i
  have dx : Disjoint X X' := hx.mono subset_union_left subset_union_left
  have dt : Disjoint T T' := hx.mono subset_union_right subset_union_right
  have dy : Disjoint Y Y' := hd.mono subset_union_left subset_union_left
  have dv : Disjoint V V' := hd.mono subset_union_right subset_union_right
  refine ⟨v,union_subset a.active b'.active,?_,?_,?_,union_subset a.charge b'.charge,
    ?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact a.merge_protected b' hd h
    rw [union_comm V,union_comm Y,union_comm T]
    exact b'.merge_protected a hd.symm h
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨a.apart,
      hx.mono subset_union_left subset_union_right⟩,disjoint_union_right.mpr
      ⟨hx.symm.mono subset_union_left subset_union_right,b'.apart⟩⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨a.clear,
      hd.mono subset_union_left subset_union_right⟩,disjoint_union_right.mpr
      ⟨hd.symm.mono subset_union_left subset_union_right,b'.clear⟩⟩
  · rw [card_union_of_disjoint dx,card_union_of_disjoint dt,a.paired,b'.paired]
  · rw [card_union_of_disjoint dy,card_union_of_disjoint dt,a.cost,b'.cost,mul_add]
  · rw [card_union_of_disjoint dv,card_union_of_disjoint dt,a.reserve,b'.reserve]
  intro g hg
  rcases mem_union.mp hg with h|h
  · exact a.merge_edits b' hd (fun _ h => ite_eq_left h) h
  rw [union_comm X,union_comm T,union_comm Y]
  exact b'.merge_edits a hd.symm
    (fun _ h => ite_eq_right (fun u => disjoint_left.mp dx u h)) h

end Cluster

end QGCT.Quantum.Residual.Frame
