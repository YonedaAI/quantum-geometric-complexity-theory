module

public import QGCT.Gap.FanSpectrum

/-!
# Comparisons in a self-dual rank pool

Include every self-dual function monotone within each equal-rank
stratum. For a monotone rank whose values on complements have
constant sum, this pool compares exactly the initially comparable
pairs in the same stratum.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Folds

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n h : ℕ} {r : BitString n → ℕ} {x y : BitString n}

structure Symmetric (r : BitString n → ℕ) (h : ℕ) : Prop where
  mono : Monotone r
  sum : ∀ x, r x + r (mirror x) = h

def full (r : BitString n → ℕ) : Pool n :=
  {f | SelfDual f ∧ ∀ x y, x ≤ y → r x = r y → f x = true → f y = true}

theorem full_inputs (r : BitString n → ℕ) : inputs n ⊆ full r := by
  rintro _ ⟨i,rfl⟩
  exact ⟨fun _ => rfl,fun _ _ h _ => Bool.le_iff_imp.mp (h i)⟩

theorem full_dual (r : BitString n → ℕ) : DualPool (full r) :=
  fun _ h => h.1

theorem full_fits (r : BitString n → ℕ) : RankFits r (full r) :=
  fun x y h he _ hf => hf.2 x y h he

theorem reflected (hxy : precedes (full r) x y) : precedes (full r) (mirror y) (mirror x) := by
  intro f hf
  rw [hf.1 y,hf.1 x,Bool.not_eq_true',Bool.not_eq_true']
  exact fun hy => Bool.eq_false_iff.mpr fun hx =>
    Bool.false_ne_true (hy.symm.trans (hxy _ hf hx))

def cut (r : BitString n → ℕ) (t : ℕ) (i : Fin n) (x : BitString n) :=
  if r x ≤ t then true else if r (mirror x) ≤ t then false else x i

theorem Symmetric.cut_mem (hr : Symmetric r h) {t : ℕ} (ht : 2*t < h) (i : Fin n) :
    cut r t i ∈ full r := by
  constructor
  · intro z
    have := hr.sum z
    unfold cut
    rw [mirror_mirror]
    split_ifs <;> first | rfl | omega
  intro x y h he
  have hu : r (mirror x) = r (mirror y) := by
    have := hr.sum x
    have := hr.sum y
    omega
  unfold cut
  rw [he,hu]
  split_ifs <;> first | exact id | exact Bool.le_iff_imp.mp (h i)

theorem Symmetric.low (hr : Symmetric r h) (i : Fin n) (hxy : precedes (full r) x y)
    (hy : r x ≤ r (mirror y)) : r y ≤ r x := by
  by_contra! hh
  have ht : 2*r x < h := by have := hr.sum y; omega
  have hc (j : Fin n) : r x < r (mirror y) ∧ y j = true := by
    have hu := hxy _ (hr.cut_mem ht j)
    simp only [cut,le_refl,ite_true,not_le.mpr hh,ite_false] at hu
    specialize hu trivial
    split at hu
    · contradiction
    exact ⟨lt_of_not_ge (by assumption),hu⟩
  have he : mirror y ≤ x := by
    intro j
    rw [show mirror y j = !(y j) by rfl,(hc j).2]
    exact Bool.false_le _
  exact (hc i).1.not_ge (hr.mono he)

theorem Symmetric.order (hr : Symmetric r h) (i : Fin n) (hxy : precedes (full r) x y) :
    x ≤ y ∧ r x = r y := by
  have h₁ := hxy.le (full_inputs _)
  refine ⟨h₁,le_antisymm (hr.mono h₁) ?_⟩
  rcases le_total (r x) (r (mirror y)) with hl | hu
  · exact hr.low i hxy hl
  have hh := hr.low i (reflected hxy) (by rwa [mirror_mirror])
  have := hr.sum x
  have := hr.sum y
  omega

end QGCT.Gap.Slices.Folds
