module

public import QGCT.Gap.PointedPrice

/-!
# Tests for lower bounds on families of outputs

Use a base assignment and an ordered list of nearby assignments.
Each changing input bit starts at a common value and changes in
at most one test. The selected outputs start at the opposite value.
If two selected sets of changes are nested, their first elements
must agree. Antichains automatically satisfy this condition.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin m}

structure Screen (n m : ℕ) where
  base : BitString n
  row : Fin m → BitString n
  sign : Bool
  oriented : ∀ i j, row j i ≠ base i → base i = sign
  disjoint : ∀ i j k, row j i ≠ base i → row k i ≠ base i → j = k

namespace Screen

def active (A : Screen n m) (f : BooleanFunction n) :=
  univ.filter fun i => f (A.row i) ≠ f A.base

def Wrong (A : Screen n m) (f : BooleanFunction n) := f A.base ≠ A.sign

def Earlier (A : Screen n m) (f : BooleanFunction n) (i : Fin m) :=
  ∃ j < i, j ∈ A.active f

variable {A : Screen n m} {j' : Fin n}

@[simp] theorem mem_active : i ∈ A.active f ↔ f (A.row i) ≠ f A.base := by simp [active]

theorem earlier_mono (he : A.active f ⊆ A.active g) (hi : A.Earlier f i) :
    A.Earlier g i := by
  obtain ⟨j,hj,hv⟩ := hi
  exact ⟨j,hj,he hv⟩

theorem clean (h : i ∈ A.active (fun z => z j')) :
    ¬A.Wrong (fun z => z j') := fun he => he (A.oriented j' i (mem_active.mp h))

theorem only (h : i ∈ A.active (fun z => z j')) :
    ¬A.Earlier (fun z => z j') i := by
  rintro ⟨k,hk,hu⟩
  exact hk.ne (A.disjoint j' k i (mem_active.mp hu) (mem_active.mp h))

end Screen

structure Family (A : Screen n m) where
  select : Pool n
  wrong : ∀ f ∈ select, A.Wrong f
  live : ∀ f ∈ select, (A.active f).Nonempty
  nested : ∀ f ∈ select, ∀ g ∈ select, A.active f ⊆ A.active g →
    ∀ i ∈ A.active f, A.Earlier g i → A.Earlier f i

variable {A : Screen n m}

def antichain (A : Screen n m) (S : Pool n)
    (hw : ∀ f ∈ S, A.Wrong f) (hl : ∀ f ∈ S, (A.active f).Nonempty)
    (ha : ∀ f ∈ S, ∀ g ∈ S, A.active f ⊆ A.active g → A.active f = A.active g) :
    Family A where
  select := S
  wrong := hw
  live := hl
  nested f hf g hg he _ _ hi := Screen.earlier_mono (ha f hf g hg he).symm.subset hi

def uniform (A : Screen n m) (S : Pool n) (hd : 0 < d)
    (hw : ∀ f ∈ S, A.Wrong f) (hl : ∀ f ∈ S, (A.active f).card = d) : Family A :=
  antichain A S hw (fun f hf => card_pos.mp (hd.trans_eq (hl f hf).symm))
    (fun f hf g hg he => eq_of_subset_of_card_le he (by rw [hl f hf,hl g hg]))

namespace Family

variable {P : Family A}

def Avoids (P : Family A) (f : BooleanFunction n) (i : Fin m) :=
  ∀ g ∈ P.select, A.active g ⊆ A.active f → i ∉ A.active g

def Charges (P : Family A) (f : BooleanFunction n) (i : Fin m) :=
  i ∈ A.active f ∧ (A.Earlier f i ∨ A.Wrong f ∧ P.Avoids f i)

def paid (P : Family A) (S : Pool n) :=
  univ.filter fun i => ∃ f ∈ S, P.Charges f i

def outputs (P : Family A) (S : Pool n) := (S ∩ P.select).toFinset

theorem avoids_anti (he : A.active f ⊆ A.active g) (hi : P.Avoids g i) : P.Avoids f i :=
  fun u hu h => hi u hu (h.trans he)

theorem selected (hf : f ∈ P.select) :
    P.Charges f i ↔ i ∈ A.active f ∧ A.Earlier f i := by
  refine ⟨fun h => ⟨h.1,h.2.resolve_right fun hh => hh.2 f hf (subset_refl _) h.1⟩,
    fun h => ⟨h.1,Or.inl h.2⟩⟩

theorem mem_paid : i ∈ P.paid S ↔ ∃ f ∈ S, P.Charges f i := by simp [paid]

theorem mem_outputs : f ∈ P.outputs S ↔ f ∈ S ∧ f ∈ P.select := by simp [outputs]

theorem first (hf : f ∈ S) (hi : P.Charges f i) : i ∈ P.paid S :=
  mem_paid.mpr ⟨f,hf,hi⟩

theorem later (P : Family A) (hf : f ∈ S) (hi : i ∈ A.active f)
    (hj : j ∈ A.active f) (he : j < i) : i ∈ P.paid S :=
  first hf ⟨hi,.inl ⟨j,he,hj⟩⟩

theorem nested_charge (hf : f ∈ P.select) (hg : A.Wrong g)
    (he : A.active g ⊆ A.active f) (hi : P.Charges f i) (hu : i ∈ A.active g) :
    P.Charges g i := by
  refine ⟨hu,or_iff_not_imp_left.mpr fun hn => ⟨hg,fun u ht hh hv => hn ?_⟩⟩
  exact Screen.earlier_mono hh (P.nested u ht f hf (hh.trans he) i hv ((selected hf).mp hi).2)

end Family

end QGCT.Gap.Library.Arc
