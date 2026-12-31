module

public import QGCT.Cuts.Coupon

/-!
# One OR per sampled pattern suffices for the next background
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def part (H : Finset (BitString n)) (f : BooleanFunction n) : BooleanFunction n :=
  flag (H.filter fun y => f y)

theorem part_mem (H : Finset (BitString n)) (f : BooleanFunction n) :
    part H f ∈ ground H := flag_mem (filter_subset _ _)

def mix (H : Finset (BitString n)) (b f : BooleanFunction n) : BooleanFunction n :=
  fun y => b y || part H f y

def loadSet {α : Type*} (H : Finset (BitString n)) (b : BooleanFunction n)
    (z : α → BooleanFunction n) (J : Finset α) : Pool n :=
  insert b (ground H) ∪ (fun j => mix H b (z j)) '' (J : Set α)

theorem paid_load {α : Type*} (P : Fee n) (H : Finset (BitString n))
    (b : BooleanFunction n) (z : α → BooleanFunction n) (J : Finset α) :
    P.value (loadSet H b z J) ≤ P.value (insert b (ground H)) + J.card := by
  induction J using Finset.induction_on with
  | empty => simp [loadSet]
  | @insert j J hj ih =>
    have he : loadSet H b z (insert j J) = insert (mix H b (z j)) (loadSet H b z J) := by
      simp only [loadSet,coe_insert,Set.image_insert_eq,Set.union_insert]
    have hb : b ∈ loadSet H b z J := Or.inl (Set.mem_insert _ _)
    have hf : part H (z j) ∈ loadSet H b z J :=
      Or.inl (Set.mem_insert_of_mem _ (part_mem H _))
    have hu : P.value (insert (mix H b (z j)) (loadSet H b z J)) ≤
        P.value (loadSet H b z J) + 1 :=
      P.step _ .or (fun i => if i.val = 0 then b else part H (z j))
        (fun _ => by split <;> assumption)
    rw [he,card_insert_of_notMem hj,Nat.cast_succ]
    linarith

variable {i : ℕ}

def increase (r : Row n) (H : Finset (BitString n)) (b : BooleanFunction n) (z : Draws n i) :=
  r.value (loadSet H b z univ) - r.value (insert b (ground H))

theorem increase_pos (r : Row n) (H : Finset (BitString n)) (b : BooleanFunction n)
    (z : Draws n i) : 0 ≤ increase r H b z :=
  sub_nonneg.mpr (r.mono Set.subset_union_left)

theorem increase_budget {I : Type*} [Fintype I] (p : Model n I)
    (H : Finset (BitString n)) (b : BooleanFunction n) (z : Draws n i) :
    ∑ j, increase (p.row j) H b z ≤ (tries i:ℝ) := by
  simp only [increase,sum_sub_distrib,sub_le_iff_le_add']
  simpa [Model.fee] using paid_load (p.fee univ) H b z univ

end QGCT.Cuts
