module

public import QGCT.Gap.GuardComparePrice

/-!
# No direct transmission of the distinguished output

Both new columns depend on the fresh comparison bit.
They are distinct from one another and from every
column pulled back from the old cube.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

open QGCT.Gap.PairTests.Isolation.Xor (Moves)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}


def view (r m : ℕ) : BitString (r+1+7*m) → BitString r := Fin.tail ∘ Xor.old (r+1) m

def row (m : ℕ) (b : Bool) (s : BitString r) : BitString (r+1+7*m) :=
  Xor.includeOld (r+1) m (Xor.pin b s)

@[simp] theorem old_include (r m : ℕ) (s : BitString r) :
    Xor.old r m (Xor.includeOld r m s) = s := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Xor.old,Xor.includeOld,right_install,ih]

@[simp] theorem view_row (m : ℕ) (b : Bool) (s : BitString r) : view r m (row m b s) = s := by
  simp [view,row,Xor.pin]

theorem view_surjective (r m : ℕ) : Function.Surjective (view r m) :=
  fun s => ⟨row m false s,view_row _ _ _⟩

theorem along_image (U : Pool r) (m : ℕ) :
    along U m = (fun f => f ∘ Xor.old r m) '' U := by
  induction m with
  | zero => exact (Set.image_id U).symm
  | succ m ih =>
    rw [along,extend,ih,Set.image_image]
    rfl

def lower (g : Wire r) (m : ℕ) : Wire (r+1+7*m) := chain (low g) m

def upper (g : Wire r) (m : ℕ) : Wire (r+1+7*m) := high g ∘ Xor.old (r+1) m

theorem columns (g : Wire r) (U : Pool r) (m : ℕ) :
    replace g U m = insert (lower g m) (insert (upper g m) ((fun w => w ∘ view r m) '' U)) := by
  rw [replace,attach,along_image,sides,copies,Set.image_insert_eq,Set.image_image]
  rfl

@[simp] theorem lower_row (g : Wire r) (m : ℕ) (b : Bool) (s : BitString r) :
    lower g m (row m b s) = (b && g s) := by rw [lower,row,Xor.chain_include,low_pin]

@[simp] theorem upper_row (g : Wire r) (m : ℕ) (b : Bool) (s : BitString r) :
    upper g m (row m b s) = (b || g s) := by simp [upper,row]

theorem lower_ne_upper (hg : ¬Static g) (m : ℕ) : lower g m ≠ upper g m := by
  obtain ⟨s,hs⟩ := nonstatic_values hg true
  intro h
  have he := congrFun h (row m false s)
  simp [hs] at he

theorem lower_fresh (hg : ¬Static g) (m : ℕ) (w : Wire r) : lower g m ≠ w ∘ view r m := by
  obtain ⟨s,hs⟩ := nonstatic_values hg true
  intro h
  have he := congrFun h (row m false s)
  have he' := congrFun h (row m true s)
  simp [hs] at he he'
  exact Bool.false_ne_true (he.symm.trans he')

theorem upper_fresh (hg : ¬Static g) (m : ℕ) (w : Wire r) : upper g m ≠ w ∘ view r m := by
  obtain ⟨s,hs⟩ := nonstatic_values hg false
  intro h
  have he := congrFun h (row m false s)
  have he' := congrFun h (row m true s)
  simp [hs] at he he'
  exact Bool.false_ne_true (he.symm.trans he')

theorem column_count (hg : ¬Static g) (U : Pool r) (m : ℕ) :
    (replace g U m).ncard = U.ncard + 2 := by
  let S := (fun w : Wire r => w ∘ view r m) '' U
  have hh : upper g m ∉ S := by
    rintro ⟨w,_,hw⟩
    exact upper_fresh hg _ _ hw.symm
  have hl : lower g m ∉ insert (upper g m) S := by
    intro h
    obtain ⟨w,_,hw⟩ := (Set.mem_insert_iff.mp h).resolve_left (lower_ne_upper hg m)
    exact lower_fresh hg _ _ hw.symm
  have hi : Function.Injective (fun w : Wire r => w ∘ view r m) := by
    intro u v he
    funext x
    simpa using congrFun he (row m false x)
  rw [columns,Set.ncard_insert_of_notMem hl,Set.ncard_insert_of_notMem hh,
    Set.ncard_image_of_injective _ hi]

theorem column_old (hg : ¬Static g) (U : Pool r) (m : ℕ) (w : Wire r) :
    w ∘ view r m ∈ replace g U m ↔ w ∈ U := by
  rw [columns]
  constructor
  · intro h
    have h' := (Set.mem_insert_iff.mp h).resolve_left (lower_fresh hg m w).symm
    obtain ⟨u,hu,he⟩ := (Set.mem_insert_iff.mp h').resolve_left (upper_fresh hg m w).symm
    have hh : u = w := by funext x; simpa using congrFun he (row m false x)
    exact hh ▸ hu
  exact fun h => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨w,h,rfl⟩)

end QGCT.Gap.PairTests.Isolation.Guard
