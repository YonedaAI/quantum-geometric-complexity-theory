module

public import QGCT.Gap.TupleProbeLift

/-!
# Conjoining each old function with its selector

The leaf records only the first varying response at its own
address. Every nonconstant section is already available.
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


def leaf (v : Fin k → BooleanFunction n) (j : Fin k) : BooleanFunction (n+(k+1)) :=
  fun x => x (Fin.natAdd n j.succ) && lift k (v j) x

theorem leaf_blank (v : Fin k → BooleanFunction n) (j : Fin k) :
    leaf v j ∘ pin n (blank k) = fun _ => false := by
  funext x
  simp [leaf,pin,blank]

theorem leaf_mark (v : Fin k → BooleanFunction n) (j : Fin k) (i : Fin (k+1)) :
    leaf v j ∘ pin n (mark i) = if j.succ = i then v j else fun _ => false := by
  funext x
  have hh : lift k (v j) (pin n (mark i) x) = v j x := congrFun (lift_pin _ _) x
  simp only [Function.comp_apply,leaf,hh]
  rw [show pin n (mark i) x (Fin.natAdd n j.succ) =
    decide (j.succ = i) from Fin.append_right _ _ _]
  split <;> simp_all

theorem leaf_sees {j : Fin k} (h : sees (leaf v j) i) : j.succ = i := by
  by_contra hn
  apply h
  rw [leaf_mark,ite_eq_right hn,leaf_blank]

theorem leaf_records {j : Fin k} {a : Fin (k+1) × Bool} (h : records (leaf v j) a) :
    a = (j.succ,true) := by
  obtain ⟨i,b⟩ := a
  have hi : j.succ = i := leaf_sees h.1
  subst i
  cases b with
  | true => rfl
  | false =>
    obtain ⟨i,hi,hs⟩ := h.2
    exact (hi.ne (leaf_sees hs).symm).elim

theorem leaf_event (hv : ∀ i, ¬ Static (v i)) (j : Fin k) :
    records (leaf v j) (j.succ,true) := by
  constructor
  · intro he
    rw [leaf_mark,ite_eq_left rfl,leaf_blank] at he
    exact hv j ⟨false,he⟩
  change Cut.Live (pin n (mark j.succ)) (leaf v j)
  rintro ⟨b,hb⟩
  rw [leaf_mark,ite_eq_left rfl] at hb
  exact hv j ⟨b,hb⟩

theorem leaf_image (v : Fin k → BooleanFunction n) (j : Fin k) :
    images {leaf v j} ⊆ {v j} := by
  rintro _ ⟨i,y,hy,hl,rfl⟩
  rw [Set.mem_singleton_iff] at hy
  subst y
  rw [leaf_mark]
  split
  · exact Set.mem_singleton _
  next h => exact (hl ⟨false,(leaf_mark v j i).trans (ite_eq_right h)⟩).elim

theorem leaf_cost (hv : ∀ i, ¬ Static (v i)) (j : Fin k)
    (h : up k (Set.range v) ⊆ U) :
    Run (meters n k) {U} {insert (leaf v j) U} 1 := by
  let a := fun x : BitString (n+(k+1)) => x (Fin.natAdd n j.succ)
  let w := fun i : Fin 2 => if i.val = 0 then a else lift k (v j)
  have hw (i) : w i ∈ U := by
    apply h
    unfold w
    split
    · exact Or.inl ⟨_,rfl⟩
    exact Or.inr ⟨_,⟨j,rfl⟩,rfl⟩
  apply issue_one (o:=.and) (w:=w) hw rfl
  apply single_record (j:=(j.succ,true))
  · exact (leaf_image _ _).trans (Set.singleton_subset_iff.mpr
      (lift_mem (hv j) (h (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩))))
  intro b hb
  obtain ⟨y,hy,ha⟩ := mem_marks.mp hb
  rw [Set.mem_singleton_iff] at hy
  subst y
  exact mem_insert.mpr (Or.inl (leaf_records ha))

end Probe

end QGCT.Gap.Tuple
