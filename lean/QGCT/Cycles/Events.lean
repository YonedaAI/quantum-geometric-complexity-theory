module

public import QGCT.Cycles.Prune

/-!
# Deleting idle rows of a temporal network

The remaining size is one row per track plus one per occurrence of a
track in a nonsingleton stage class. Each deletion is valid for every
visible subset and coefficient field.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Contract

variable {I J L K : Type*}

variable [Fintype X] [DecidableEq X] {D : Network α X} {π : Equiv.Perm X}

def events (g : Stage α X) :=
  univ.filter fun x => ∃ y, g.key y=g.key x ∧ y≠x

def expense (D : Network α X) := (D.map (fun g => #(events g))).sum

def saved (D : Network α X) :=
  univ.filter fun x : Row D => x.1=0 ∨ x.2∈events (layer D x.1.val)

@[simp] theorem expense_nil : expense ([] : Network α X)=0 := rfl

@[simp] theorem expense_cons (g : Stage α X) (D : Network α X) :
    expense (g::D)=#(events g)+expense D := rfl

@[simp] theorem expense_append (D E : Network α X) :
    expense (D++E) = expense D + expense E := by simp [expense]

theorem events_le (g : Stage α X) : #(events g) ≤ Fintype.card X := card_le_univ _

theorem expense_sum (D : Network α X) :
    ∑ i : Fin D.length, #(events (layer D (i.val+1))) = expense D := by
  induction D with
  | nil => simp
  | cons g D ih =>
    rw [List.length_cons,Fin.sum_univ_succ,expense_cons]
    exact congrArg (#(events g)+·) ih

theorem saved_card (D : Network α X) :
    #(saved D)=Fintype.card X + expense D := by
  rw [saved,card_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,← expense_sum]
  congr 1
  · simp
  apply sum_congr rfl
  intro i _
  simp only [Fin.succ_ne_zero,false_or,Fin.val_succ]
  rw [← card_filter]
  simp

theorem singleton_source (D : Network α X) (π : Equiv.Perm X) (S : Set α) (x : Row D)
    (hx : x.2∉events (layer D x.1.val)) (z : Row D)
    (he : (labels D π).source S z=(labels D π).source S x) : z=x := by
  rcases x with ⟨i,x⟩
  rcases z with ⟨j,y⟩
  obtain rfl : j=i := congrArg (fun v => v.1.1) he
  by_contra hn
  exact hx (mem_filter.mpr ⟨mem_univ _,y,congrArg (fun v => v.1.2) he,fun h =>
    hn (by rw [h])⟩)

theorem idle_removable (D : Network α X) (π : Equiv.Perm X) :
    Removable (labels D π) (saved D)ᶜ (fun x => x.1.val) := by
  rintro ⟨⟨i,hi⟩,x⟩ h
  have hn : ¬ ((⟨i,hi⟩:Fin (D.length+1))=0 ∨ x∈events (layer D i)) :=
    fun hh => mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,hh⟩)
  cases i with
  | zero => exact (hn (.inl rfl)).elim
  | succ i =>
    have hk : i<D.length := by omega
    refine ⟨(⟨i,by omega⟩,x),Nat.lt_succ_self _,fun S => ?_⟩
    have hs := singleton_source D π S (⟨i+1,hi⟩,x) (fun he => hn (.inr he))
    rw [target_eq,cylinder_step D π i hk]
    refine ⟨rfl,hs,fun z he => (cylinder D π).injective ?_⟩
    rw [cylinder_step D π i hk]
    exact hs _ he.symm

universe u

/-- Removing all idle rows leaves the difference above the baseline
unchanged. The number of retained rows depends only on stage activity. -/
theorem compress (D : Network α X) (π : Equiv.Perm X) :
    ∃ P : BinaryPool α (Fin (Fintype.card X + expense D)) (Row D),
      ∀ (K : Type u) [Field K] (S : Set α) (r : ℕ),
        IsLeast (ranks K (labels D π) S) (D.length*Fintype.card X+r) →
          IsLeast (ranks K P S) (expense D+r) := by
  obtain ⟨n,Q,hn,hq⟩ := prune.{u} _ (idle_removable D π)
  have hh := card_add_card_compl (saved D)
  rw [saved_card] at hh
  have he := Nat.add_right_cancel (hn.trans hh.symm)
  subst n
  rw [Fintype.card_prod,Fintype.card_fin,Nat.add_mul,one_mul] at hh
  refine ⟨Q,fun K _ S r h => ?_⟩
  obtain ⟨s,hs,he⟩ := (hq K S _).mp h.1
  refine ⟨?_,fun a ha => ?_⟩
  · rwa [show expense D + r=s from by omega]
  have hx := h.2 ((hq K S _).mpr ⟨a,ha,rfl⟩)
  omega

end Contract

end Switching

end QGCT.Cycles
