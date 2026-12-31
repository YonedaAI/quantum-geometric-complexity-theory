module

public import QGCT.Gap.TupleProbeClean

/-!
# Sharpness of the lower bound for unmixed programs

Old computations, single marked columns and their running OR
form a shared CSLib program. No gate in this program mixes
addresses while supplying an unserved label.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}

variable {o : Op} {w : Fin (signature.Arity o) → BooleanFunction (n+(k+1))}

open Indicator (part)

theorem leaf_unique {j : Fin k} (h : changes (leaf v j) i) : j.succ = i := by
  rcases h with h|h
  · exact leaf_sees h
  by_contra hn
  exact h ⟨false,(leaf_mark v j i).trans (ite_eq_right hn)⟩

theorem leaf_unmixed (j : Fin k) (U : Pool (n+(k+1))) : ¬ Mixed U (leaf v j) := by
  rintro ⟨_,i,⟨hl,_⟩,l,hn,h⟩
  exact hn ((leaf_unique h).symm.trans (leaf_unique (Or.inr hl)))

theorem part_unmixed (hv : ∀ i, ¬ Static (v i)) {I : Finset (Fin k)} {j : Fin k}
    (hi : part v I ∈ U) (hj : leaf v j ∈ U) :
    ¬ Mixed U (part v (insert j I)) := by
  rintro ⟨_,i,⟨hl,h⟩,_⟩
  cases i using Fin.cases with
  | zero => exact hl ⟨true,part_zero _ _⟩
  | succ i =>
    have hm : i ∈ insert j I := by
      by_contra hn
      exact hl ⟨false,(part_mark _ _ _).trans (ite_eq_right hn)⟩
    have he := (part_mark v _ i).trans (ite_eq_left hm)
    have hh : ∃ x ∈ U, x ∘ pin n (mark i.succ) = v i ∧ records x (i.succ,true) := by
      rcases mem_insert.mp hm with rfl|hm
      · exact ⟨_,hj,(leaf_mark _ _ _).trans (ite_eq_left rfl),leaf_event hv i⟩
      exact ⟨_,hi,(part_mark _ _ _).trans (ite_eq_left hm),(part_record hv _ _).mpr hm⟩
    obtain ⟨x,hx,hv,hs,hl⟩ := hh
    rcases h with h|⟨_,h⟩
    · exact h _ hx _ (hv.trans he.symm)
    exact h _ hx hs hl

theorem Clean.append_leaf (h : Clean U c) (j : Fin k) (hu : up k (Set.range v) ⊆ U) :
    Clean (insert (leaf v j) U) (c+1) := by
  let a := fun x : BitString (n+(k+1)) => x (Fin.natAdd n j.succ)
  let w := fun i : Fin 2 => if i.val = 0 then a else lift k (v j)
  have hw (i) : w i ∈ U := by
    apply hu
    unfold w
    split
    · exact Or.inl ⟨_,rfl⟩
    exact Or.inr ⟨_,⟨j,rfl⟩,rfl⟩
  exact h.extend (o:=.and) (w:=w) hw rfl (leaf_unmixed _ _)

theorem Clean.append_part (h : Clean U c) (hv : ∀ i, ¬ Static (v i))
    {I : Finset (Fin k)} {j : Fin k} (hi : part v I ∈ U) (hj : leaf v j ∈ U) :
    Clean (insert (part v (insert j I)) U) (c+1) := by
  let w := fun i : Fin 2 => if i.val = 0 then part v I else leaf v j
  have hw (i) : w i ∈ U := by unfold w; split <;> assumption
  apply h.extend (o:=.or) (w:=w) hw _ (part_unmixed hv hi hj)
  funext x
  change (part v I x || leaf v j x) = _
  apply Bool.eq_iff_iff.mpr
  simp [part,leaf,lift,data]
  exact ((or_congr Iff.rfl or_comm).trans or_assoc.symm).symm

theorem clean_parts (hv : ∀ i, ¬ Static (v i)) (I : Finset (Fin k)) :
    Clean (insert (part v I) (up k (Set.range v)))
      (poolCost (Set.range v) + 2*I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    have he : part v ∅ = fun x => x (Fin.natAdd n 0) := by funext x; simp [part]
    have hm : part v ∅ ∈ up k (Set.range v) := Or.inl ⟨_,he.symm⟩
    rw [Set.insert_eq_of_mem hm,card_empty,mul_zero,add_zero]
    exact clean_old _ _
  | @insert j I hj ih =>
    let U := up k (Set.range v)
    let V := insert (part v I) U
    let W := insert (leaf v j) V
    have huv : U ⊆ V := Set.subset_insert _ _
    have hvw : V ⊆ W := Set.subset_insert _ _
    have h := (ih.append_leaf j huv).append_part hv (hvw (Set.mem_insert _ _)) (Set.mem_insert _ _)
    rw [card_insert_of_notMem hj,show poolCost (Set.range v) + 2*(I.card+1) =
      poolCost (Set.range v) + 2*I.card + 1 + 1 by omega]
    exact h.weaken (Set.insert_subset_insert (huv.trans hvw))

theorem clean_optimal (hv : ∀ i, ¬ Static (v i)) :
    IsLeast {g | Clean {mux v} g} (poolCost (Set.range v) + 2*k) := by
  constructor
  · have h := clean_parts hv univ
    rw [card_univ,Fintype.card_fin] at h
    exact h.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  rintro g ⟨p,hp,hs⟩
  exact unmixed hv (Set.singleton_subset_iff.mp hp) hs


end Probe

end QGCT.Gap.Tuple
