module

public import QGCT.Consistency.Band

/-!
# Exact propagation to a canonical local conflict

A mistaken answer leads to a violated equation on canonical words
with the same unit suffix. It is possible to preserve both the answer
and the direction of the original error while descending.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

structure Fault (F : Set Word) (k n j m : ℕ) (ρ : Formula) (x y z : Word) : Prop where
  first : Band k n j m ρ x
  second : Band k n j m ρ y
  third : Band k n j m ρ z
  failed : Fails F x y z
  shape : (Thin x ∧ y = x ∧ z = x) ∨
    (Deletion.Split x y z ∧ y ≠ z ∧
      y.length + delta n = x.length ∧ z.length + delta n = x.length)

def Broken (F : Set Word) (k n j m : ℕ) (ρ : Formula) :=
  ∃ x y z : Word, Fault F k n j m ρ x y z

theorem Fault.congr (h : Fault F k n j m ρ x y z)
    (hx : x ∈ F ↔ x ∈ G) (hy : y ∈ F ↔ y ∈ G) (hz : z ∈ F ↔ z ∈ G) :
    Fault G k n j m ρ x y z :=
  ⟨h.first,h.second,h.third,h.failed.congr hx hy hz,h.shape⟩

theorem Fault.executable (h : Fault F k n j m ρ x y z)
    (f : Word → Bool) (hf : ∀ x, x ∈ F ↔ f x = true) :
    conflict x y z (f x) (f y) (f z) = true :=
  (conflict_iff f x y z).mpr (h.failed.congr (hf x) (hf y) (hf z))

theorem Fault.strict (h : Fault F k n j m ρ x y z)
    (hl : Thin x → (x ∈ F ↔ leaf x = true)) :
    Deletion.Split x y z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      y.length = z.length ∧ y.length + delta n = x.length ∧
      ¬(x ∈ F ↔ y ∈ F ∨ z ∈ F) := by
  rcases h.failed with ⟨_,_,ht,hf⟩|⟨hs,hf⟩
  · exact False.elim (hf (hl ht))
  have hy := hs.1.length
  have hz := hs.2.1.length
  rcases h.shape with ⟨_,rfl,_⟩|⟨_,hne,h₁,h₂⟩
  · omega
  exact ⟨hs,fun he => by rw [he] at hy; omega,fun he => by rw [he] at hz; omega,
    hne,by omega,h₁,hf⟩

theorem Band.propagate {x : Word} (h : Band k n j m ρ x) (hu : Units ρ) (he : ¬ Right F x) :
    ∃ u v w, Fault F k n j m ρ u v w ∧ ¬ Right F u ∧
      (u ∈ F ↔ x ∈ F) ∧ u.Sublist x := by
  by_cases ht : Thin x
  · have hl : ¬(x ∈ F ↔ leaf x = true) := fun hh => he (hh.trans ht.correct.symm)
    exact ⟨x,x,x,⟨h,h,h,Or.inl ⟨rfl,rfl,ht,hl⟩,Or.inl ⟨ht,rfl,rfl⟩⟩,
      he,Iff.rfl,List.Sublist.refl x⟩
  obtain ⟨y,z,hs,hy,hz,hne,h₁,h₂⟩ := h.split hu ht
  by_cases hl : x ∈ F ↔ y ∈ F ∨ z ∈ F
  · have hd : (¬ Right F y ∧ (y ∈ F ↔ x ∈ F)) ∨
        (¬ Right F z ∧ (z ∈ F ↔ x ∈ F)) := by
      have := hs.correct
      unfold Right at *
      tauto
    rcases hd with hy'|hz'
    · obtain ⟨u,v,w,hf,hr,hg,hu'⟩ := hy.propagate hu hy'.1
      exact ⟨u,v,w,hf,hr,hg.trans hy'.2,hu'.trans hs.1.sublist⟩
    obtain ⟨u,v,w,hf,hr,hg,hu'⟩ := hz.propagate hu hz'.1
    exact ⟨u,v,w,hf,hr,hg.trans hz'.2,hu'.trans hs.2.1.sublist⟩
  exact ⟨x,y,z,⟨h,hy,hz,Or.inr ⟨hs,hl⟩,Or.inr ⟨hs,hne,h₁,h₂⟩⟩,
    he,Iff.rfl,List.Sublist.refl x⟩
termination_by x.length
decreasing_by
  · exact hs.1.length
  · exact hs.2.1.length

theorem Band.right (h : Band k n j m ρ x) (hu : Units ρ) (hc : ¬ Broken F k n j m ρ) :
    Right F x := by
  by_contra he
  obtain ⟨u,v,w,hf,_⟩ := h.propagate hu he
  exact hc ⟨u,v,w,hf⟩


end QGCT.Consistency
