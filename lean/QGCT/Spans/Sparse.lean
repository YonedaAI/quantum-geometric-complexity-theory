module

public import QGCT.Spans.Bill
public import QGCT.Cuts.Subset

/-!
# Sparse parities modulo a local space of projections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def outside (C : Code n) (R : Finset (BitString n)) : Finset (Fin n) :=
  univ.filter (fun i => ¬ C.Fits R (lit i))

@[simp] theorem outside_mem (i : Fin n) : i ∈ outside C R ↔ ¬ C.Fits R (lit i) := by
  simp [outside]

theorem outside_anti (h : C.words ⊆ D.words) (R : Finset (BitString n)) :
    outside D R ⊆ outside C R :=
  fun _ hi => (outside_mem _).mpr fun hf => (outside_mem _).mp hi (fits_mono h hf)

theorem plus_comm (f g : BooleanFunction n) : plus f g = plus g f := by
  funext x
  exact Bool.xor_comm _ _

local instance : Std.Commutative (plus (n := n)) := ⟨plus_comm⟩
local instance : Std.Associative (plus (n := n)) := ⟨plus_assoc⟩

def bundle (A : Finset (Fin n)) := A.fold plus (fun _ => false) lit

@[simp] theorem bundle_empty : bundle (∅ : Finset (Fin n)) = (fun _ => false) := by
  simp [bundle]

theorem bundle_insert {i : Fin n} {A : Finset (Fin n)} (hi : i ∉ A) :
    bundle (insert i A) = plus (lit i) (bundle A) := by rw [bundle,fold_insert hi,bundle]

theorem bundle_single (i : Fin n) : bundle {i} = lit i := by
  change bundle (insert i ∅) = lit i
  rw [bundle_insert (notMem_empty i),bundle_empty]
  funext x
  simp [plus]

theorem split_bundle (A B : Finset (Fin n)) :
    bundle A = plus (bundle (A \ B)) (bundle (B ∩ A)) := by
  have ht : plus (bundle (A \ B ∪ A ∩ B)) (bundle ((A \ B) ∩ (A ∩ B))) =
      plus (bundle (A \ B)) (bundle (A ∩ B)) := fold_union_inter
  rw [sdiff_union_inter,disjoint_iff_inter_eq_empty.mp (disjoint_sdiff_inter A B),
    bundle_empty,show plus (bundle A) (fun _ => false) = bundle A by funext x; simp [plus]] at ht
  rw [inter_comm B A]
  exact ht

theorem internal {A : Finset (Fin n)} (hh : ∀ i ∈ A, C.Fits R (lit i)) :
    C.Fits R (bundle A) := by
  induction A using Finset.induction_on with
  | empty => rw [bundle_empty]; exact fits_mem R C.zero
  | @insert i A hi ih =>
    rw [bundle_insert hi]
    exact fits_plus (hh _ (mem_insert_self ..)) (ih fun j hj => hh _ (mem_insert_of_mem hj))

theorem discard (C : Code n) (R : Finset (BitString n)) (A : Finset (Fin n)) :
    C.Fits R (plus (bundle A) (bundle (outside C R ∩ A))) := by
  rw [split_bundle A (outside C R),cancel]
  refine internal ?_
  intro i hi
  exact of_not_not ((outside_mem i).not.mp (mem_sdiff.mp hi).2)

theorem marginal (r : Row n) (C : Code n) (A : Finset (Fin n)) :
    gain r C (bundle A) = gain r C (bundle (outside C r.points ∩ A)) :=
  shift_eq r (discard _ _ _)

end QGCT.Spans
