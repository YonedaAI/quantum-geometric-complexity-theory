module

public import QGCT.Gap.GuardConstantTransfer

/-!
# Exact literal spectra with arbitrary ancillary outputs

Each listed comparison must be nontrivial. The unchanged
ancillary pool can be arbitrary, including both constants.
The inverse replays all removed lines of the original
types after recovering a program for the varying columns.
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


theorem varying_step (hg : ¬Static g) {V : Pool r} (h : V ⊆ varying U) (m : ℕ) :
    replace g V m ⊆ varying (replace g U m) := by
  rw [columns,columns]
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl|hw
  · exact ⟨Set.mem_insert _ _,chain_nonstatic (low_live hg) m⟩
  rcases Set.mem_insert_iff.mp hw with rfl|hw
  · refine ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),?_⟩
    rintro ⟨c,he⟩
    exact upper_fresh hg m (fun _ => c) he
  obtain ⟨u,hu,rfl⟩ := hw
  refine ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨_,(h hu).1,rfl⟩),?_⟩
  rintro ⟨c,he⟩
  exact (h hu).2 ⟨c,funext fun x => by simpa using congrFun he (row m false x)⟩

theorem varying_sub (h : Valid L) (U : Pool r) :
    outputs L (varying U) ⊆ varying (outputs L U) := by
  induction L with
  | nil => exact Set.Subset.rfl
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    exact varying_step (lifted h.head L) (ih h.tail) m

theorem varying_demand (L : List (Wire r × ℕ)) (U : Pool r) :
    varying (demand L U) ⊆ demand L (varying U) := by
  rw [demand_eq,demand_eq]
  rintro w ⟨h|h,hw⟩
  · exact Or.inl h
  exact Or.inr ⟨h,hw⟩

theorem color_sub (h : Valid L) (U : Pool r) :
    colors (demand L U) ⊆ colors (outputs L U) := by
  intro c hc
  have hm := mem_colors.mp hc
  rw [demand_eq] at hm
  apply mem_colors.mpr
  rcases hm with ⟨m,hm⟩|hm
  · exact (h _ hm ⟨c,rfl⟩).elim
  exact (old_columns h U (fun _ => c)).mpr hm

theorem positive (h : Valid L) (hl : L ≠ []) : 0 < r := by
  obtain ⟨⟨g,m⟩,hg⟩ := List.exists_mem_of_ne_nil _ hl
  by_contra! hr
  have hz : r = 0 := by omega
  subst r
  apply h _ hg
  exact ⟨g (ground 0),funext fun x => congrArg g (Subsingleton.elim x _)⟩

theorem spectrum_all (h : Valid L) (U : Pool r) (k b t : ℕ) :
    Raw (outputs L U) k b t ↔
      ∃ j i, k = j + extra L ∧ b = i + extra L ∧ Raw (demand L U) j i t := by
  constructor
  · intro hp
    by_cases hl : L = []
    · subst L
      exact ⟨_,_,rfl,rfl,hp⟩
    apply Constants.restore (positive h hl) (color_sub h U) _ hp
    rintro k b t ⟨p,hp,hb,ht⟩
    obtain ⟨j,i,hj,hi,s,hs,hb',ht'⟩ :=
      (spectrum h (moving U) k b t).mp ⟨p,(varying_sub h U).trans hp,hb,ht⟩
    exact ⟨j,i,hj,hi,s,(varying_demand _ _).trans hs,hb',ht'⟩
  rintro ⟨j,i,rfl,rfl,p,hp,rfl,rfl⟩
  exact forward L hp

end Pack

end QGCT.Gap.PairTests.Isolation.Guard
