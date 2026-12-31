module

public import QGCT.Gap.ColorRatio

/-!
# Mycielski's construction and its disjointness representation

The fractional recurrence used below is due to Larsen, Propp
and Ullman, J. Graph Theory 19 (1995), 411–416,
doi:10.1002/jgt.3190190313. Here we also control the number of
coordinates required by the disjointness representation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

namespace Myc

variable {V I : Type} {G : V → V → Prop} {a b N : ℕ}

abbrev Next (V : Type) := Option (V ⊕ V)
def old (v : V) : Next V := some (.inl v)
def shadow (v : V) : Next V := some (.inr v)

def edge (G : V → V → Prop) : Next V → Next V → Prop
  | none, none => False
  | none, some (.inl _) => False
  | none, some (.inr _) => True
  | some (.inl _), none => False
  | some (.inr _), none => True
  | some (.inl u), some (.inl v) => G u v
  | some (.inl u), some (.inr v) => G u v
  | some (.inr u), some (.inl v) => G u v
  | some (.inr _), some (.inr _) => False

def support (M : Model G I) (u : Next V) : Set (Option (I ⊕ V)) :=
  {x | match u, x with
    | none, some (.inr _) => True
    | some (.inl v), some (.inl i) => i ∈ M.support v
    | some (.inr v), some (.inl i) => i ∈ M.support v
    | some (.inl v), some (.inr w) => w = v
    | some (.inr _), none => True
    | _, _ => False}

variable (M : Model G I)

theorem separation (u v : Next V) (h : edge G u v) :
    Disjoint (support M u) (support M v) := by
  apply Set.disjoint_left.mpr
  intro x
  rcases u with _ | (u | u) <;> rcases v with _ | (v | v) <;>
    simp only [edge] at h
  all_goals rcases x with _ | (i | w) <;> simp [support]
  all_goals first
    | exact fun hu => Set.disjoint_left.mp ((M.conflict _ _).mp h) hu
    | intro hu hv
      have he : u = v := hu.symm.trans hv
      rw [← he] at h
      obtain ⟨i,hi⟩ := M.inhabited u
      exact Set.disjoint_left.mp ((M.conflict _ _).mp h) hi hi

theorem intersection [Nonempty V] (u v : Next V) (h : ¬edge G u v) :
    ¬Disjoint (support M u) (support M v) := by
  apply Set.not_disjoint_iff.mpr
  obtain ⟨z⟩ := ‹Nonempty V›
  rcases u with _ | (u | u) <;> rcases v with _ | (v | v) <;> simp only [edge] at h
  · exact ⟨some (.inr z),trivial,trivial⟩
  · exact ⟨some (.inr v),trivial,rfl⟩
  · exact (h trivial).elim
  · exact ⟨some (.inr u),rfl,trivial⟩
  all_goals first
    | exact (h trivial).elim
    | exact ⟨none,trivial,trivial⟩
    | obtain ⟨i,hi,hj⟩ := Set.not_disjoint_iff.mp (mt (M.conflict _ _).mpr h)
      exact ⟨some (.inl i),hi,hj⟩

def model [Nonempty V] : Model (edge G) (Option (I ⊕ V)) where
  support := support M
  inhabited u := by
    obtain ⟨z⟩ := ‹Nonempty V›
    rcases u with _ | (u | u)
    · exact ⟨some (.inr z),trivial⟩
    · exact ⟨some (.inr u),rfl⟩
    exact ⟨none,trivial⟩
  conflict u v := ⟨separation M _ _,not_imp_not.mp (intersection M u v)⟩

theorem covered [Nonempty V] [Fintype V] [Fintype I] (hc : M.Covered) : (model M).Covered := by
  rintro (_ | (i | v))
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨shadow v,trivial⟩
  · obtain ⟨w,hw⟩ := hc i
    exact ⟨old w,hw⟩
  exact ⟨none,trivial⟩

end Myc

end QGCT.Gap.Slices.Colors
