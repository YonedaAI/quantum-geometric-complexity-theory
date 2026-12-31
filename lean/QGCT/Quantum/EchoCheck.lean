module

public import QGCT.Quantum.EchoOccurrences

/-!
# Constraint cliques and agreement along arbitrary fanout
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {u v : Site C} {A : Finset (Site C)}

def group (C : Circuit signature n 1) (v : Site C) : Finset (Site C) :=
  match stage C v with
  | none => ∅
  | some g => ports C g

lemma group_iff : u ∈ group C v ↔ ∃ g, u ∈ ports C g ∧ v ∈ ports C g := by
  unfold group
  cases h : stage C v <;> simp [h]

lemma group_bound (v : Site C) : (group C v).card ≤ 3 := by
  unfold group
  cases stage C v with
  | none => simp
  | some g => exact ports_card C g

def linked (C : Circuit signature n 1) (v : Site C) : Finset (Site C) :=
  insert v (insert (ahead C v) (insert (behind C v) (group C v)))

lemma linked_symm (h : u ∈ linked C v) : v ∈ linked C u := by
  simp only [linked,mem_insert,group_iff] at h ⊢
  rcases h with rfl|rfl|rfl|⟨g,hu,hv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl (behind_ahead _).symm))
  · exact Or.inr (Or.inl (ahead_behind _).symm)
  exact Or.inr (Or.inr (Or.inr ⟨_,hv,hu⟩))

def venue (C : Circuit signature n 1) : Venue (Site C) 6 where
  near := linked C
  refl := fun _ => mem_insert_self _ _
  symm := linked_symm
  bound _ := (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right (group_bound _) _)) _)) _)

lemma clique (hu : u ∈ ports C g) (hv : v ∈ ports C g) : u ∈ (venue C).near v :=
  mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (group_iff.mpr ⟨_,hu,hv⟩)))

def value (C : Circuit signature n 1) (x : BitString n) (v : Site C) :=
  C.program.trace interpretation x (source C v)

def Coherent (C : Circuit signature n 1) (A : Finset (Site C)) (x y : BitString n) :=
  ∀ u ∈ A, ∀ v ∈ (venue C).near u, value C x u ≠ value C y u →
    value C x v ≠ value C y v → v ∈ A

lemma Coherent.same (p : Coherent C A x y) (h : u ∈ (venue C).near v)
    (hu : value C x u ≠ value C y u) (hv : value C x v ≠ value C y v) :
    u ∈ A ↔ v ∈ A :=
  ⟨fun e => p _ e _ ((venue C).symm h) hu hv,fun e => p _ e _ h hv hu⟩

lemma Coherent.compl (p : Coherent C A x y) : Coherent C Aᶜ x y := by
  intro u hu v hv h₁ h₂
  exact mem_compl.mpr fun e => mem_compl.mp hu ((p.same hv h₂ h₁).mp e)

lemma Coherent.whole (p : Coherent C A x y)
    (h : source C u = source C v) (hu : value C x u ≠ value C y u) :
    u ∈ A ↔ v ∈ A := by
  let w := source C u
  let f := rotate C w
  have hg (t : Site C) (ht : t ∈ copies C w) :
      value C x t ≠ value C y t := by
    rw [value,value,copies_iff.mp ht]
    exact hu
  have step (t : Site C) (ht : t ∈ copies C w ∧ (u ∈ A ↔ t ∈ A)) :
      f t ∈ copies C w ∧ (u ∈ A ↔ f t ∈ A) := by
    have hm : f t ∈ copies C w := (cyclic C w).apply_mem_iff.mpr ht.1
    have he : f t = ahead C t := by rw [ahead,copies_iff.mp ht.1]
    have hn : f t ∈ (venue C).near t := he.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    exact ⟨hm,ht.2.trans (p.same hn (hg _ hm) (hg _ ht.1)).symm⟩
  have hx : u ∈ copies C w := copies_iff.mpr rfl
  have hy : v ∈ copies C w := copies_iff.mpr h.symm
  exact (CompleteCrossing.propagate (fun t => t ∈ copies C w ∧ (u ∈ A ↔ t ∈ A))
    step ⟨hx,Iff.rfl⟩ ((cyclic C w).2 hx hy)).2

end QGCT.Quantum.Echo
