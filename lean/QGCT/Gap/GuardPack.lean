module

public import QGCT.Gap.GuardColumns

/-!
# Packing every output into separate comparison coordinates

Each list entry names one old output and a number of
fresh seven-bit terms. Entries can overlap arbitrarily
on the old inputs and may even name the same signal.
Only the ancillary pool is transmitted without change.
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

namespace Pack

variable {L : List (Wire r × ℕ)}


def arity : List (Wire r × ℕ) → ℕ
  | [] => r
  | (_,m) :: L => arity L + 1 + 7*m

def total (L : List (Wire r × ℕ)) := (L.map Prod.snd).sum

def extra (L : List (Wire r × ℕ)) := 2*L.length + 11*total L

def baseRow : (L : List (Wire r × ℕ)) → BitString (arity L) → BitString r
  | [] => id
  | (_,m) :: L => baseRow L ∘ view (arity L) m

def demand : List (Wire r × ℕ) → Pool r → Pool r
  | [], U => U
  | (g,_) :: L, U => demand L (insert g U)

def outputs : (L : List (Wire r × ℕ)) → Pool r → Pool (arity L)
  | [], U => U
  | (g,m) :: L,U => replace (g ∘ baseRow L) (outputs L U) m

def Valid (L : List (Wire r × ℕ)) := ∀ a ∈ L, ¬Static a.1

theorem Valid.head (h : Valid ((g,m)::L)) : ¬Static g := h _ List.mem_cons_self

theorem Valid.tail (h : Valid ((g,m)::L)) : Valid L :=
  fun _ h' => h _ (List.mem_cons_of_mem _ h')

@[simp] theorem total_cons (g : Wire r) (m : ℕ) (L : List (Wire r × ℕ)) :
    total ((g,m)::L) = m + total L := by simp [total]

@[simp] theorem extra_cons (g : Wire r) (m : ℕ) (L : List (Wire r × ℕ)) :
    extra ((g,m)::L) = extra L + tolls m := by
  rw [extra,List.length_cons,total_cons,extra,tolls]
  omega

theorem width (L : List (Wire r × ℕ)) : arity L = r + L.length + 7*total L := by
  induction L with
  | nil => simp [arity,total]
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    rw [arity,List.length_cons,total_cons]
    omega

theorem base_surjective (L : List (Wire r × ℕ)) : Function.Surjective (baseRow L) := by
  induction L with
  | nil => exact Function.surjective_id
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    exact ih.comp (view_surjective (arity L) m)

theorem lifted (hg : ¬Static g) (L : List (Wire r × ℕ)) : ¬Static (g ∘ baseRow L) := by
  rintro ⟨c,hc⟩
  apply hg
  refine ⟨c,?_⟩
  funext x
  obtain ⟨y,rfl⟩ := base_surjective L x
  exact congrFun hc y

theorem demand_eq (L : List (Wire r × ℕ)) (U : Pool r) :
    demand L U = {g | ∃ m, (g,m) ∈ L} ∪ U := by
  induction L generalizing U with
  | nil => simp [demand]
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    rw [demand,ih]
    ext f
    simp [exists_or]
    tauto

theorem outputs_insert (L : List (Wire r × ℕ)) (g : Wire r) (U : Pool r) :
    outputs L (insert g U) = insert (g ∘ baseRow L) (outputs L U) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨f,m⟩ := a
    change replace (f ∘ baseRow L) (outputs L (insert g U)) m = insert
      (g ∘ baseRow L ∘ view (arity L) m) (replace (f ∘ baseRow L) (outputs L U) m)
    rw [ih,columns,columns,Set.image_insert_eq]
    ext z
    simp only [Set.mem_insert_iff,Function.comp_assoc]
    tauto

theorem count (h : Valid L) (U : Pool r) : (outputs L U).ncard = U.ncard + 2*L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    change (replace (g ∘ baseRow L) (outputs L U) m).ncard = _
    rw [column_count (lifted h.head L),ih h.tail,List.length_cons]
    omega

theorem old_columns (h : Valid L) (U : Pool r) (w : Wire r) :
    w ∘ baseRow L ∈ outputs L U ↔ w ∈ U := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    exact (column_old (lifted h.head L) (outputs L U) m (w ∘ baseRow L)).trans (ih h.tail)

end Pack

end QGCT.Gap.PairTests.Isolation.Guard
