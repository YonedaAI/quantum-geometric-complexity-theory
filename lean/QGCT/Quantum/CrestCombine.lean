module

public import QGCT.Quantum.CrestDispatch

/-!
# Combining preassigned edits and protected markers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x y z : BitString n} {g h q u v : Fin C.size}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {X' : Finset (Fin n)} {r : Fin C.size} {Y' : Finset (Fin C.size)} {z' : BitString n}

open scoped Classical

variable {f f' : Fin C.size → Form (Wire n C.size)} {μ μ' ν ν' : Fin n → Fin C.size}
    {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}

namespace Dispatch

variable (a : D.Dispatch k P X T Y V z f μ ν)

include a

lemma merge_edits (hx : X ⊆ S) (hy : Y ⊆ U)
    (he : Fixed y z X) (hg : g ∈ Y) :
    (f g).deps ⊆ (D.form g).deps ∧ ∃ R Q, D.EditAt 6 P S U ∅ U y g R Q (f g) := by
  obtain ⟨hs,R,Q,hR,h₁,hQ,h₂,ho,hl,hp,hv⟩ := a.edits _ hg
  refine ⟨hs,R,Q,hR,h₁,hQ.trans hx,h₂,ho,fun _ => hl hg,?_,?_⟩
  · intro q hq
    obtain ⟨h₁,h₂,h₃,r,hr,h₄⟩ := hp q hq
    exact ⟨h₁,h₂,h₃,r,hy hr,h₄⟩
  exact fun x px e u => hv x px e (fun i hi => (u _ hi).trans (he i (hQ hi)))

theorem combine (b' : D.Dispatch k P X' T' Y' V' z' f' μ' ν')
    (hx : Disjoint (X ∪ T) (X' ∪ T')) (hd : Disjoint (Y ∪ V) (Y' ∪ V')) :
    ∃ v F m r, D.Dispatch k P (X ∪ X') (T ∪ T') (Y ∪ Y') (V ∪ V') v F m r := by
  let v := fun i => if i ∈ X then z i else z' i
  let F := fun g => if g ∈ Y then f g else f' g
  let m := fun i => if i ∈ T then μ i else μ' i
  let r := fun i => if i ∈ T then ν i else ν' i
  have dx : Disjoint X X' := hx.mono subset_union_left subset_union_left
  have dt : Disjoint T T' := hx.mono subset_union_right subset_union_right
  have dy : Disjoint Y Y' := hd.mono subset_union_left subset_union_left
  have dv : Disjoint V V' := hd.mono subset_union_right subset_union_right
  have hp : Disjoint (Y ∪ Y') (V ∪ V') := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨a.clear,hd.mono subset_union_left subset_union_right⟩,
      disjoint_union_right.mpr ⟨hd.symm.mono subset_union_left subset_union_right,b'.clear⟩⟩
  have fy (g) (h : g ∈ Y) : F g = f g := ite_eq_left h
  have fy' (g) (h : g ∈ Y') : F g = f' g := ite_eq_right (disjoint_right.mp dy h)
  have mt (i) (h : i ∈ T) : m i = μ i := ite_eq_left h
  have mt' (i) (h : i ∈ T') : m i = μ' i := ite_eq_right (disjoint_right.mp dt h)
  have rt (i) (h : i ∈ T) : r i = ν i := ite_eq_left h
  have rt' (i) (h : i ∈ T') : r i = ν' i := ite_eq_right (disjoint_right.mp dt h)
  have edits (g) (h : g ∈ Y ∪ Y') :
      (F g).deps ⊆ (D.form g).deps ∧
      ∃ R Q, D.EditAt 6 P (X ∪ X') (Y ∪ Y') ∅ (Y ∪ Y') v g R Q (F g) := by
    rcases mem_union.mp h with h|h
    · rw [fy _ h]
      exact a.merge_edits subset_union_left subset_union_left (fun _ hi => ite_eq_left hi) h
    rw [fy' _ h]
    exact b'.merge_edits subset_union_right subset_union_right
      (fun _ hi => ite_eq_right (disjoint_right.mp dx hi)) h
  have hs (g) (h : g ∈ Y ∪ Y') : g ∈ D.live ∧ (F g).deps ⊆ (D.form g).deps :=
    ⟨D.mass_live (union_subset a.charge b'.charge h),(edits _ h).1⟩
  refine ⟨v,F,m,r,union_subset a.active b'.active,?_,hp,union_subset a.charge b'.charge,
    ?_,?_,?_,edits,?_⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨a.apart,
      hx.mono subset_union_left subset_union_right⟩,disjoint_union_right.mpr
      ⟨hx.symm.mono subset_union_left subset_union_right,b'.apart⟩⟩
  · rw [card_union_of_disjoint dx,card_union_of_disjoint dt]
    have := a.paired
    have := b'.paired
    omega
  · rw [card_union_of_disjoint dy,card_union_of_disjoint dv,card_union_of_disjoint dx]
    have := a.cost
    have := b'.cost
    omega
  · rw [a.reserve,b'.reserve,cover,cover,cover,union_biUnion]
    congr 1
    · exact biUnion_congr rfl fun i hi => by rw [mt _ hi,rt _ hi]
    exact biUnion_congr rfl fun i hi => by rw [mt' _ hi,rt' _ hi]
  intro i hi
  rcases mem_union.mp hi with h|h
  · rw [mt _ h,rt _ h]
    exact (a.path _ h).expand subset_union_left subset_union_left
      (fun _ hi => ite_eq_left hi) hs fy
  rw [mt' _ h,rt' _ h]
  exact (b'.path _ h).expand subset_union_right subset_union_right
    (fun _ hi => ite_eq_right (disjoint_right.mp dx hi)) hs fy'

lemma pressure (S : Finset (Fin n)) (U : Finset (Fin C.size)) :
    D.pressure (S ∪ (X ∪ T)) (U ∪ (Y ∪ V)) ≤ D.pressure S U + 31*T.card := by
  have := card_union_le S (X ∪ T)
  have := card_union_le U (Y ∪ V)
  have := card_union_le X T
  have := card_union_le Y V
  have := a.paired
  have := a.cost
  unfold Frame.pressure
  omega

end Dispatch

end QGCT.Quantum.Residual.Frame
