module

public import QGCT.Consistency.Front

/-!
# Propagating an arbitrary wrong answer without changing the tag

A report can be chosen independently at every shorter length.
Either a terminal answer is inconsistent with its unit clauses,
or the designated deletion identity is violated. In both cases
the violating parent has the same answer as the original error.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {tag : BitString r} {F : Set Word}

def InClass (tag : BitString r) (x : Word) := ∃ y, x = Locks.code tag ++ y

theorem InClass.lower (h : InClass tag x) : extent r ≤ x.length := by
  obtain ⟨v,rfl⟩ := h
  rw [List.length_append,Locks.code_size]
  omega

structure Clash (F : Set Word) (tag : BitString r) (n : ℕ) (x y z : Word) : Prop where
  first : InClass tag x
  second : InClass tag y
  third : InClass tag z
  bound : x.length ≤ n
  shape : (Thin x ∧ y = x ∧ z = x) ∨ Front x y z
  wrong : ¬ Right F x
  fails : Fails F x y z

theorem Clash.lengths (h : Clash F tag n x y z) :
    extent r ≤ x.length ∧ x.length ≤ n ∧ extent r ≤ y.length ∧ y.length ≤ n ∧
      extent r ≤ z.length ∧ z.length ≤ n :=
  ⟨h.first.lower,h.bound,h.second.lower,h.fails.lengths.1.trans h.bound,h.third.lower,
    h.fails.lengths.2.trans h.bound⟩

theorem Clash.run (h : Clash (Master.language f) tag n x y z) :
    conflict x y z (f x) (f y) (f z) = true :=
  (conflict_iff f _ _ _).mpr h.fails

theorem Clash.branch (h : Clash F tag n x y z) (hc : Thin x → (x ∈ F ↔ leaf x = true)) :
    Front x y z ∧ ¬(x ∈ F ↔ y ∈ F ∨ z ∈ F) := by
  have hn : ¬ Thin x := fun ht => h.wrong ((hc ht).trans ht.correct.symm)
  refine ⟨h.shape.resolve_left (fun hh => hn hh.1),?_⟩
  exact (h.fails.resolve_left (fun hh => hn hh.2.2.1)).2

theorem propagate {x : Word} (hx : (Locks.code tag ++ x).length ≤ n)
    (he : ¬Right F (Locks.code tag ++ x)) :
    ∃ u v w, Clash F tag n u v w ∧ (u ∈ F ↔ Locks.code tag ++ x ∈ F) ∧
      u.Sublist (Locks.code tag ++ x) := by
  by_cases ht : Thin x
  · have hh := thin_lift tag ht
    have hn : ¬ (Locks.code tag ++ x ∈ F ↔ leaf (Locks.code tag ++ x) = true) :=
      fun hp => he (hp.trans hh.correct.symm)
    exact ⟨_,_,_,⟨⟨x,rfl⟩,⟨x,rfl⟩,⟨x,rfl⟩,hx,Or.inl ⟨hh,rfl,rfl⟩,he,
      Or.inl ⟨rfl,rfl,hh,hn⟩⟩,Iff.rfl,List.Sublist.refl _⟩
  obtain ⟨y,z,h⟩ := front_exists ht
  have hs := front_lift tag h
  by_cases hp : Locks.code tag ++ x ∈ F ↔
      Locks.code tag ++ y ∈ F ∨ Locks.code tag ++ z ∈ F
  · have ht : (¬ Right F (Locks.code tag ++ y) ∧
        (Locks.code tag ++ y ∈ F ↔ Locks.code tag ++ x ∈ F)) ∨
        (¬ Right F (Locks.code tag ++ z) ∧
        (Locks.code tag ++ z ∈ F ↔ Locks.code tag ++ x ∈ F)) := by
      have := hs.split.correct
      unfold Right at *
      tauto
    rcases ht with hy|hz
    · obtain ⟨u,v,w,hh,hv,hw⟩ := propagate (hs.1.length.le.trans hx) hy.1
      exact ⟨u,v,w,hh,hv.trans hy.2,hw.trans hs.1.sublist⟩
    obtain ⟨u,v,w,hh,hv,hw⟩ := propagate (hs.2.1.length.le.trans hx) hz.1
    exact ⟨u,v,w,hh,hv.trans hz.2,hw.trans hs.2.1.sublist⟩
  exact ⟨_,_,_,⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩,hx,Or.inr hs,he,Or.inr ⟨hs.split,hp⟩⟩,
    Iff.rfl,List.Sublist.refl _⟩
termination_by x.length
decreasing_by
  · exact h.1.length
  · exact h.2.1.length

end QGCT.Consistency.Fragment
