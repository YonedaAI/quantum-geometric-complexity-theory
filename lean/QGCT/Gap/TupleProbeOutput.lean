module

public import QGCT.Gap.TupleProbe

/-!
# Exactly two records per varying output

The extra common bit comes first and has constant true
as its marked section. Every other marked row contributes
the required old function and both types of records.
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


theorem final_images (hv : ∀ i, ¬ Static (v i)) :
    images {mux v} = Set.range v := by
  ext f
  constructor
  · rintro ⟨i,_,h,hv',rfl⟩
    rw [Set.mem_singleton_iff] at h
    subst_vars
    cases i using Fin.cases with
    | zero => exact (hv' ⟨true,funext (Indicator.active _)⟩).elim
    | succ i => exact ⟨i,(cofactor v i).symm⟩
  rintro ⟨i,rfl⟩
  refine ⟨i.succ,mux v,rfl,?_,cofactor v i⟩
  exact fun ⟨a,h⟩ => hv i ⟨a,(cofactor v i).symm.trans h⟩

theorem sees_all (hv : ∀ i, ¬ Static (v i)) (j : Fin (k+1)) :
    sees (mux v) j := by
  intro h
  have he := h.trans (funext (inactive v))
  cases j using Fin.cases with
  | zero =>
    have hh := congrFun he (fun _ => false)
    exact (Ne.symm Bool.false_ne_true) ((Indicator.active _ _).symm.trans hh)
  | succ i => exact hv i ⟨false,(cofactor v i).symm.trans he⟩

def events (k : ℕ) := (univ : Finset (Fin k × Bool)).image (fun p => (p.1.succ,p.2))

@[simp] theorem events_card (k : ℕ) : (events k).card = 2*k := by
  have hi : Function.Injective (fun p : Fin k × Bool => (p.1.succ,p.2)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simpa using h
  simp [events,card_image_of_injective _ hi,mul_comm]

theorem final_marks (hv : ∀ i, ¬ Static (v i)) : marks {mux v} = events k := by
  ext y
  obtain ⟨j,b⟩ := y
  cases j using Fin.cases with
  | zero =>
    have he : ¬ Cut.Live (pin n (mark 0)) (mux v) := fun h => h ⟨true,funext (Indicator.active _)⟩
    cases b <;> simp [mem_marks,records,events,he]
  | succ j =>
    have he : Cut.Live (pin n (mark j.succ)) (mux v) :=
      fun ⟨a,h⟩ => hv j ⟨a,(cofactor _ _).symm.trans h⟩
    have hh : ∃ i, i < j.succ := ⟨0,Fin.succ_pos _⟩
    cases b <;> simp [mem_marks,records,events,he,hh,sees_all hv]

theorem output_volume (hv : ∀ i, ¬ Static (v i)) :
    volume {mux v} = (Set.range v).ncard + 2*k := by
  rw [volume,final_images hv,final_marks hv,events_card]

end Probe

end QGCT.Gap.Tuple
