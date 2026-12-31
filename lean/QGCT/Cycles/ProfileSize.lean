module

public import QGCT.Cycles.ProfilePrice

/-!
# At most fourteen rows per table entry and one auxiliary row
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

open Contract

variable [Fintype I]

theorem touch_events (i : I) (c : Bool) : #(events (touch (α:=α) i c)) ≤ 2 := by
  have hh : events (touch (α:=α) i c) ⊆ ({none,port i c} : Finset (Track I)) := by
    intro x hx
    obtain ⟨_,y,hy,hne⟩ := mem_filter.mp hx
    simp only [touch] at hy
    by_cases h : x=port i c
    · simp [h]
    simp only [ite_eq_right h] at hy
    split at hy
    · exact mem_insert.mpr (.inl hy.symm)
    contradiction
  exact (card_le_card hh).trans ((card_insert_le _ _).trans (by simp))

theorem bypass_expense (L : List I) : expense (bypass (α:=α) L) ≤ 4*L.length := by
  induction L with
  | nil => simp [bypass]
  | cons j L ih =>
    change expense (touch j false :: touch j true :: bypass (α:=α) L) ≤ _
    rw [expense_cons,expense_cons,List.length_cons]
    have h₁ := touch_events (α:=α) j false
    have h₂ := touch_events (α:=α) j true
    omega

theorem two_groups (g : Stage α (Track I)) (f f' : I → Track I)
    (h : ∀ x y, g.key y=g.key x → y≠x → x∈Set.range f ∨ x∈Set.range f') :
    #(events g) ≤ 2*Fintype.card I := by
  have hh : events g ⊆ (univ.image f ∪ univ.image f') := by
    intro x hx
    obtain ⟨_,y,hy,hne⟩ := mem_filter.mp hx
    simpa only [mem_union,mem_image,mem_univ,true_and,Set.mem_range] using h x y hy hne
  apply (card_le_card hh).trans
  rw [two_mul,← card_univ]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem merge_events : #(events (merge (α:=α) (I:=I))) ≤ 2*Fintype.card I := by
  apply two_groups _ mid stop
  rintro (_|i|i|i) y hy hn
  · rcases y with _|j|j|j <;> simp [merge,stop] at hy hn
  · rcases y with _|j|j|j <;> simp [merge,stop] at hy hn
    contradiction
  · exact .inl ⟨i,rfl⟩
  exact .inr ⟨i,rfl⟩

theorem cleanup_events :
    #(events (cleanup (α:=α) (Set.range ((twist (I:=I)).symm ∘ entry)))) ≤
      2*Fintype.card I := by
  let H := Set.range ((twist (I:=I)).symm ∘ entry)
  apply two_groups _ start mid
  intro x y hy hn
  have h : x∉H := fun hx => hn (cleanup_fixed (S:=(∅:Set α)) hx
    (Prod.ext hy rfl))
  rcases x with _|i|i|i
  · exact (h ⟨none,rfl⟩).elim
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨i,rfl⟩
  exact (h ⟨some i,rfl⟩).elim

variable [Nonempty I]

theorem compare_events (D : Tables α I) : #(events (compare D)) ≤ 2*Fintype.card I := by
  apply two_groups _ start mid
  rintro (_|i|i|i) y hy hn
  · rcases y with _|j|j|j <;> simp [compare,start] at hy hn
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨i,rfl⟩
  rcases y with _|j|j|j <;> simp [compare,start] at hy hn
  contradiction

theorem freely_events : #(events (freely (α:=α) (I:=I))) ≤ Fintype.card I := by
  have hh : events (freely (α:=α) (I:=I)) ⊆ univ.image mid := by
    intro x hx
    obtain ⟨_,y,hy,hne⟩ := mem_filter.mp hx
    rcases x with _|i|i|i
    · rcases y with _|j|j|j <;> simp [freely,mid] at hy hne
    · rcases y with _|j|j|j <;> simp [freely,mid] at hy hne
      contradiction
    · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rcases y with _|j|j|j <;> simp [freely,mid] at hy hne
    contradiction
  exact (card_le_card hh).trans (card_image_le.trans_eq card_univ)

theorem base_bound (D : Tables α I) : base D ≤ 11*Fintype.card I := by
  have h := bypass_expense (α:=α) (order I)
  rw [show (order I).length=Fintype.card I by simp [order]] at h
  have hc := compare_events D
  have hf := freely_events (α:=α) (I:=I)
  have hm := merge_events (α:=α) (I:=I)
  have hl := cleanup_events (α:=α) (I:=I)
  simp only [base,network,close,stages,expense_append,expense_cons,expense_nil]
  omega

theorem row_bound (D : Tables α I) : rows D ≤ 14*Fintype.card I+1 := by
  rw [rows,track_count]
  have hb := base_bound D
  omega

end Profiles

end Switching

end QGCT.Cycles
