module

public import QGCT.Quantum.CliffProbe

/-!
# Adding a fresh local restriction to a family of tests
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {z : BitString n} {g h q : Fin C.size} {T : Finset (Fin n)} {e : ℕ}
    {t : Fin C.size}

open scoped Classical

variable {E : Frame C A π} {R R' : Finset (Fin n)}
variable {J J' : Finset (Fin C.size)}

namespace Probe

variable (a : D.Probe k P T)

def inputs (a : D.Probe k P T) := a.assigned ∪ a.kept

def gates (a : D.Probe k P T) := a.paid ∪ a.reserve

lemma keep : T ⊆ a.kept := subset_union_left.trans a.retain

include a in
lemma sub : T ⊆ D.active := a.keep.trans (subset_union_right.trans a.active)

variable (b' : D.Probe k P {i})

private lemma updated {I : Type} [DecidableEq I] (f h : Fin n → I) :
    (insert i T).image (Function.update f i (h i)) ⊆ T.image f ∪ ({i} : Finset _).image h := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    exact mem_union_right _ (mem_image_of_mem _ (mem_singleton_self i))
  rw [Function.update_of_ne e]
  exact mem_union_left _ (mem_image_of_mem _ ((mem_insert.mp hj).resolve_left e))

lemma grow (hx : Disjoint a.inputs b'.inputs) (hd : Disjoint a.gates b'.gates) :
    Nonempty (D.Probe k P (insert i T)) := by
  let z := fun j => if j ∈ a.assigned then a.bits j else b'.bits j
  have dx : Disjoint a.assigned b'.assigned := hx.mono subset_union_left subset_union_left
  have dy : Disjoint a.paid b'.paid := hd.mono subset_union_left subset_union_left
  have dz : Disjoint a.kept b'.kept := hx.mono subset_union_right subset_union_right
  have dv : Disjoint a.reserve b'.reserve := hd.mono subset_union_right subset_union_right
  have hn : i ∉ T := fun h =>
    disjoint_left.mp dz (a.keep h) (b'.keep (mem_singleton_self _))
  have hs : a.assigned ∪ b'.assigned ∪ (a.kept ∪ b'.kept) ⊆ D.active := by
    rw [union_union_union_comm]
    exact union_subset a.active b'.active
  have hp : Disjoint (a.assigned ∪ b'.assigned) (a.kept ∪ b'.kept) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨a.apart,hx.mono subset_union_left subset_union_right⟩,
      disjoint_union_right.mpr ⟨hx.symm.mono subset_union_left subset_union_right,b'.apart⟩⟩
  have hq : Disjoint (a.paid ∪ b'.paid) (a.reserve ∪ b'.reserve) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨a.clear,hd.mono subset_union_left subset_union_right⟩,
      disjoint_union_right.mpr ⟨hd.symm.mono subset_union_left subset_union_right,b'.clear⟩⟩
  refine ⟨⟨_,_,_,_,_,z,Function.update a.label i (b'.label i),Function.update a.gate i
    (b'.gate i),hs,hp,hq,union_subset_union a.kills b'.kills,union_subset a.charge b'.charge,
    ?_,(updated _ _).trans (union_subset_union a.bolts b'.bolts),?_,?_,?_,?_,?_,?_⟩⟩
  · refine union_subset ?_ ((updated _ _).trans (union_subset_union
      (subset_union_right.trans a.retain) (subset_union_right.trans b'.retain)))
    exact insert_subset (mem_union_right _ (b'.keep (mem_singleton_self _)))
      (a.keep.trans subset_union_left)
  · rw [card_union_of_disjoint dz,card_insert_of_notMem hn]
    have := a.spare
    have h := b'.spare
    rw [card_singleton] at h
    omega
  · rw [card_union_of_disjoint dv,card_insert_of_notMem hn]
    have := a.fee
    have h := b'.fee
    rw [card_singleton] at h
    omega
  · rw [card_union_of_disjoint dx,a.price,b'.price,card_insert_of_notMem hn,card_singleton]
  · rw [card_union_of_disjoint dy,a.gain,b'.gain,card_insert_of_notMem hn,card_singleton]
    omega
  · intro g hg
    rcases mem_union.mp hg with h|h
    · exact (a.edits _ h).expand subset_union_left (fun _ e => ite_eq_left e)
        (fun t => (mem_union.mp t).resolve_right (fun e => disjoint_left.mp dy h (b'.kills e)))
    exact (b'.edits _ h).expand subset_union_right
      (fun _ e => ite_eq_right (disjoint_right.mp dx e))
      (fun t => (mem_union.mp t).resolve_left (fun e => disjoint_right.mp dy h (a.kills e)))
  intro E he
  have e := a.later E (he.mono subset_union_left subset_union_left subset_union_left)
  have e' := b'.later E (he.mono subset_union_right subset_union_right subset_union_right)
  obtain ⟨q⟩ := e'.witness _ (mem_singleton_self i)
  apply e.grow q
  · exact fun h => disjoint_left.mp dz (a.retain (mem_union_right _ h))
      (b'.retain (mem_union_right _ (mem_image_of_mem _ (mem_singleton_self _))))
  exact fun h => disjoint_left.mp dv (a.bolts h)
    (b'.bolts (mem_image_of_mem _ (mem_singleton_self _)))

end Probe

end QGCT.Quantum.Residual.Frame
