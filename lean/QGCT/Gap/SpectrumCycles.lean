module

public import QGCT.Gap.SpectrumBasis

/-!
# A cycle through all occurrences of each variable

A finite labeling admits a permutation preserving labels
whose invariant functions are constant on every fiber.
Insert each new element just before an occurrence of the
same label, using a singleton cycle for the first occurrence.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

theorem swap_value {α : Type} (f : I → α) (x y z : I) (h : f x = f y) :
    f (Equiv.swap x y z) = f z := by
  rw [Equiv.swap_apply_def]
  split
  · subst z
    exact h.symm
  split
  · subst z
    exact h
  rfl

def ConstantOn (a : I → V) (s : Finset I) (t : I → ℕ) :=
  ∀ x ∈ s, ∀ y ∈ s, a x = a y → t x = t y

theorem grow (a : I → V) (s : Finset I) :
    ∃ σ : Equiv.Perm I, (∀ x, a (σ x) = a x) ∧ (∀ x ∉ s, σ x = x) ∧
      ∀ t : I → ℕ, (∀ i, t (σ i) = t i) → ConstantOn a s t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun _ => rfl,fun _ _ => rfl,by simp [ConstantOn]⟩
  | @insert x s hx ih =>
    obtain ⟨σ,ha,hf,hc⟩ := ih
    by_cases h : ∃ y ∈ s, a x = a y
    · obtain ⟨y,hy,he⟩ := h
      refine ⟨Equiv.swap x y * σ,?_,?_,?_⟩
      · intro z
        rw [Equiv.Perm.mul_apply,swap_value _ _ _ _ he,ha]
      · intro z hz
        rw [mem_insert] at hz
        push Not at hz
        rw [Equiv.Perm.mul_apply,hf z hz.2,
          Equiv.swap_apply_of_ne_of_ne hz.1 (fun h => hz.2 (h.symm ▸ hy))]
      intro t ht
      have hxy := ht x
      rw [Equiv.Perm.mul_apply,hf x hx,Equiv.swap_apply_left] at hxy
      have heq := hc t (fun i => by
        have hi := ht i
        rwa [Equiv.Perm.mul_apply,swap_value _ _ _ _ hxy.symm] at hi)
      intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
      · rfl
      · exact hxy.symm.trans (heq y hy _ hj' (he.symm.trans hij))
      · exact (heq _ hi' y hy (hij.trans he)).trans hxy
      exact heq _ hi' _ hj' hij
    refine ⟨σ,ha,fun i hi => hf i (fun he => hi (mem_insert_of_mem he)),?_⟩
    intro t ht i hi j hj hij
    rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
    · rfl
    · exact (h ⟨_,hj',hij⟩).elim
    · exact (h ⟨_,hi',hij.symm⟩).elim
    exact hc t ht _ hi' _ hj' hij

structure Cycles (a : I → V) where
  next : Equiv.Perm I
  fixed : ∀ i, a (next i) = a i
  unique : ∀ t : I → ℕ, (∀ i, t (next i) = t i) → ∀ i j, a i = a j → t i = t j

def cycles [Fintype I] (a : I → V) : Cycles a :=
  let h := grow a univ
  ⟨h.choose,h.choose_spec.1,fun t ht i j =>
    h.choose_spec.2.2 t ht i (mem_univ _) j (mem_univ _)⟩

end QGCT.Gap.Cover.Spectrum
