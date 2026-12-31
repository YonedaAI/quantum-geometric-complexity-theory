module

public import QGCT.Gap.TupleProbeLower

/-!
# Single-unit gates for the upper bound

A purely old wire can contribute at most one new old section.
When the old sections were already supplied, the gate can
supply one new record at unit cost.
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

theorem issue_one (hw : ∀ i, w i ∈ U) (he : applyGate o w = z)
    (ht : volume (insert z U) ≤ volume U + 1) :
    Run (meters n k) {U} {insert z U} 1 := by
  subst z
  have h : toll U (applyGate o w) = 1 := by unfold toll; omega
  simpa only [h] using issue hw

theorem single_image (hi : images {z} ⊆ {f}) (hm : marks {z} = ∅) :
    volume (insert z U) ≤ volume U + 1 := by
  rw [← Set.singleton_union,volume,volume,images_union,marks_union,hm,empty_union]
  have h := Set.ncard_mono (Set.union_subset_union hi (Set.Subset.rfl (s:=images U)))
  rw [Set.singleton_union] at h
  have hh := Set.ncard_insert_le f (images U)
  omega

theorem single_record {j : Fin (k+1) × Bool} (hi : images {z} ⊆ images U)
    (hm : marks {z} ⊆ insert j (marks U)) :
    volume (insert z U) ≤ volume U + 1 := by
  rw [← Set.singleton_union,volume,volume,images_union,marks_union,Set.union_eq_self_of_subset_left hi]
  have h := card_le_card (union_subset hm (subset_insert j _))
  have hh := card_insert_le j (marks U)
  omega

def data (n k : ℕ) (x : BitString (n+(k+1))) : BitString n := x ∘ Fin.castAdd (k+1)

def lift (k : ℕ) (f : BooleanFunction n) : BooleanFunction (n+(k+1)) := f ∘ data n k

@[simp] theorem lift_pin (f : BooleanFunction n) (w : BitString (k+1)) :
    lift k f ∘ pin n w = f := by
  funext x
  exact congrArg f (funext (Fin.append_left x w))

theorem lift_image (k : ℕ) (f : BooleanFunction n) : images {lift k f} ⊆ {f} := by
  rintro _ ⟨i,z,h,_,rfl⟩
  rw [Set.mem_singleton_iff] at h
  subst z
  rw [lift_pin]
  rfl

theorem lift_marks (k : ℕ) (f : BooleanFunction n) : marks {lift k f} = ∅ := by
  ext j
  simp [mem_marks,records,sees]

theorem lift_volume (f : BooleanFunction n) :
    volume (insert (lift k f) U) ≤ volume U + 1 :=
  single_image (lift_image _ _) (lift_marks _ _)

theorem lift_mem (hf : ¬ Static f) (hu : lift k f ∈ U) : f ∈ images U :=
  ⟨0,lift k f,hu,fun ⟨b,h⟩ => hf ⟨b,(lift_pin _ _).symm.trans h⟩,lift_pin _ _⟩

end Probe

end QGCT.Gap.Tuple
