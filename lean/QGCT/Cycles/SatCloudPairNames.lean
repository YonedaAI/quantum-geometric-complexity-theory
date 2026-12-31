module

public import QGCT.Cycles.SatCloudOdd

/-!
# One sign pin per witness position and at most two more pins

Reorder the addresses according to the prescribed sign vector without
reordering the witness positions. Both sign classes form intervals
starting at even addresses. At most one further pin per class is
needed to close the intervals under the adjacent-pair symmetry.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

abbrev Group (z : BitString r) (s : Bool) := {i : Fin r // z i = s}

def count (z : BitString r) (s : Bool) := Fintype.card (Group z s)
def size (z : BitString r) (s : Bool) := count z s + (count z s)%2
def base (b : ℕ) (s : Bool) := 2^(b+1) + if s then 2^b else 0

def address (b : ℕ) (z : BitString r) (i : Fin r) :=
  base b (z i) + ((Fintype.equivFin (Group z (z i))) ⟨i,rfl⟩).val

theorem count_le (z : BitString r) (s : Bool) : count z s ≤ r := by
  simpa only [count,Fintype.card_fin] using
    Fintype.card_le_of_injective (fun i : Group z s => i.val) Subtype.val_injective

theorem size_le (z : BitString r) (s : Bool) (hr : r < 2^b) : size z s ≤ 2^b := by
  have := count_le z s
  unfold size
  omega

theorem address_eq (b : ℕ) (z : BitString r) {s : Bool} (i : Group z s) :
    address b z i.val = base b s + ((Fintype.equivFin (Group z s)) i).val := by
  obtain ⟨i,rfl⟩ := i
  rfl

theorem base_split {s t : Bool} {i j : ℕ}
    (hi : i < 2^b) (hj : j < 2^b) (h : base b s+i = base b t+j) : s = t := by
  cases s <;> cases t <;> simp [base] at h ⊢ <;> omega

theorem address_injective (z : BitString r) (hr : r < 2^b) :
    Function.Injective (address b z) := by
  intro i j h
  have hm (i) : ((Fintype.equivFin (Group z (z i))) ⟨i,rfl⟩).val < 2^b :=
    (Fin.isLt _).trans_le ((count_le z _).trans hr.le)
  have he := base_split (hm i) (hm j) h
  let u : Group z (z i) := ⟨i,rfl⟩
  let v : Group z (z i) := ⟨j,he.symm⟩
  change address b z u.val = address b z v.val at h
  rw [address_eq b z u,address_eq b z v] at h
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h)))

theorem address_length {v : ℕ} (hv : v < 2^b) (s : Bool) :
    (encNat (base b s+v)).length = b+2 := by
  let i : QGCT.Catalog.Split.Name (b+1) := ⟨(if s then 2^b else 0)+v,by
    rw [pow_succ]
    split <;> omega⟩
  have he : base b s+v = QGCT.Catalog.Split.number i := Nat.add_assoc ..
  rw [he,QGCT.Catalog.Split.number_length]

def restriction (b : ℕ) (z : BitString r) (τ : ℕ → Bool) :=
  τ 0 = true ∧ τ 1 = true ∧ ∀ s : Bool, ∀ v < size z s, τ (base b s+v) = s

theorem mate_interval (hb : 1 ≤ b) (z : BitString r) (s : Bool)
    {v : ℕ} (hv : v < size z s) :
    ∃ u < size z s, mate (base b s+v) = base b s+u := by
  have he : base b s % 2 = 0 := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    unfold base
    rw [pow_succ,pow_succ]
    split <;> omega
  exact ⟨mate v,by unfold size mate at *;split <;> omega,by unfold mate;split_ifs <;> omega⟩

theorem symmetric (z : BitString r) (hb : 1 ≤ b) (hr : r < 2^b) :
    Symmetric (restriction b z) := by
  have hu : 2 ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ b+1)
  refine ⟨?_,fun _ h => ⟨h.1,h.2.1⟩,?_⟩
  · let τ := fun v : ℕ => decide (v < 2^(b+1) ∨ 2^(b+1)+2^b ≤ v)
    refine ⟨τ,decide_eq_true (Or.inl (by omega)),decide_eq_true (Or.inl (by omega)),
      fun s v hv => ?_⟩
    have hh := size_le z s hr
    cases s <;> simp [τ,base]
    omega
  rintro τ ⟨h₀,h₁,ht⟩
  refine ⟨h₁,h₀,fun s v hv => ?_⟩
  obtain ⟨u,hu,he⟩ := mate_interval hb z s hv
  rw [Function.comp_apply,he,ht _ _ hu]

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
