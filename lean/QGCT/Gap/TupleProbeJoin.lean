module

public import QGCT.Gap.TupleProbeLeaf

/-!
# Each OR contributes exactly one new joining record

The old sections were supplied before assembly. All records
from earlier joins and the selected leaf remain present.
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


open Indicator (part)
variable {I : Finset (Fin k)}

theorem part_blank (v : Fin k → BooleanFunction n) (I : Finset (Fin k)) :
    part v I ∘ pin n (blank k) = fun _ => false := by
  funext x
  simp [part,pin,blank]

theorem part_zero (v : Fin k → BooleanFunction n) (I : Finset (Fin k)) :
    part v I ∘ pin n (mark 0) = fun _ => true := by
  funext x
  simp [part,pin,mark]

theorem part_mark (v : Fin k → BooleanFunction n) (I : Finset (Fin k)) (i : Fin k) :
    part v I ∘ pin n (mark i.succ) = if i ∈ I then v i else fun _ => false := by
  funext x
  have hl : Fin.append x (mark i.succ) ∘ Fin.castAdd (k+1) = x :=
    funext (Fin.append_left x _)
  by_cases h : i ∈ I <;> simp [part,pin,mark,hl,(Fin.succ_ne_zero i).symm,h]

theorem part_images (v : Fin k → BooleanFunction n) (I : Finset (Fin k)) :
    images {part v I} ⊆ Set.range v := by
  rintro _ ⟨i,y,hy,hl,rfl⟩
  rw [Set.mem_singleton_iff] at hy
  subst y
  cases i using Fin.cases with
  | zero => exact (hl ⟨true,part_zero _ _⟩).elim
  | succ i =>
    rw [part_mark]
    split
    · exact ⟨i,rfl⟩
    next h => exact (hl ⟨false,(part_mark v I i).trans (ite_eq_right h)⟩).elim

theorem part_zero_sees (v : Fin k → BooleanFunction n) (I : Finset (Fin k)) :
    sees (part v I) 0 := by
  rw [sees,part_zero,part_blank]
  intro h
  exact Bool.false_ne_true (congrFun h.symm (fun _ => false))

theorem part_zero_records (v : Fin k → BooleanFunction n) (I : Finset (Fin k)) (b : Bool) :
    ¬ records (part v I) (0,b) := by
  cases b
  · simp [records]
  exact fun h => h.2 ⟨true,part_zero _ _⟩

theorem part_record (hv : ∀ i, ¬ Static (v i)) (i : Fin k) (b : Bool) :
    records (part v I) (i.succ,b) ↔ i ∈ I := by
  constructor
  · intro h
    by_contra hn
    apply h.1
    rw [part_mark,ite_eq_right hn,part_blank]
  intro hi
  have he := (part_mark v I i).trans (ite_eq_left hi)
  refine ⟨?_,?_⟩
  · intro hh
    exact hv i ⟨false,he.symm.trans (hh.trans (part_blank _ _))⟩
  cases b
  · exact ⟨0,Fin.succ_pos _,part_zero_sees v I⟩
  exact fun ⟨a,ha⟩ => hv i ⟨a,he.symm.trans ha⟩

theorem joins (hv : ∀ i, ¬ Static (v i)) {j : Fin k}
    (h : up k (Set.range v) ⊆ U) (hi : part v I ∈ U) (hj : leaf v j ∈ U) :
    volume (insert (part v (insert j I)) U) ≤ volume U + 1 := by
  apply single_record (j:=(j.succ,false))
  · apply (part_images _ _).trans
    rintro _ ⟨i,rfl⟩
    exact lift_mem (hv i) (h (Or.inr ⟨v i,⟨i,rfl⟩,rfl⟩))
  rintro ⟨i,b⟩ he
  obtain ⟨x,hx,ha⟩ := mem_marks.mp he
  rw [Set.mem_singleton_iff] at hx
  subst x
  cases i using Fin.cases with
  | zero => exact (part_zero_records _ _ _ ha).elim
  | succ i =>
    rcases mem_insert.mp ((part_record hv i b).mp ha) with rfl|h'
    · cases b
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_marks.mpr ⟨_,hj,leaf_event hv i⟩)
    exact mem_insert_of_mem (mem_marks.mpr ⟨_,hi,(part_record hv i b).mpr h'⟩)

end Probe

end QGCT.Gap.Tuple
