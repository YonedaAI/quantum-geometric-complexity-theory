module

public import QGCT.Quadrature.Delete

/-!
# Two periods force all homogeneous trace errors to vanish
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {J : Type*} [LinearOrder J] [Fintype J]
open Langlands.Arithmetic
variable {W : Finset J} {m c : Finset J → ℂ} {a b : J} {p : ℕ}

def OnZero (W : Finset J) (m : Finset J → ℂ) : Prop := ∀ A ⊆ W, m A = 0

omit [Fintype J] in
theorem lift_zero (hv : ∀ A ⊆ W, a ∉ A → m (insert a A) = m A)
    (hz : OnZero (W.erase a) m) : OnZero W m := by
  intro A ha
  by_cases hi : a ∈ A
  · have hu : A.erase a ⊆ W.erase a := erase_subset_erase _ ha
    rw [← insert_erase hi,hv _ (hu.trans (erase_subset _ _)) (notMem_erase _ _)]
    exact hz _ hu
  exact hz A fun i h => mem_erase.mpr ⟨fun e => hi (e ▸ h),ha h⟩

omit [Fintype J] in
theorem Equations.rigid (h : Equations W p m) (hp : 2 ≤ p) : OnZero W m := by
  induction W using Finset.strongInductionOn generalizing p with
  | _ W ih =>
    by_cases hw : W.Nonempty
    · have he := h.period (by omega) hw
      apply lift_zero he
      exact ih _ (erase_ssubset (min'_mem _ hw)) (h.erase (min'_mem _ hw) he) (by omega)
    · rw [not_nonempty_iff_eq_empty.mp hw] at h ⊢
      have e := h [] (by simp) (by simp)
      have ne : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      simp [expression,tails,ne] at e
      intro A ha
      rwa [subset_empty.mp ha]

omit [Fintype J] in
theorem two_periods (h : Equations W 0 m) (ha : a ∈ W) (hb : b ∈ W) (hne : b ≠ a)
    (h₁ : Paired W a m) (h₂ : Paired W b m) : OnZero W m := by
  have pa := fun A (hu : A ⊆ W) => translation ha h₁ hu
  have pb := fun A (hu : A ⊆ W.erase a) => translation hb h₂ (hu.trans (erase_subset _ _))
  refine lift_zero pa (lift_zero pb ?_)
  exact ((h.erase ha pa).erase (mem_erase.mpr ⟨hne,hb⟩) pb).rigid (by decide)

theorem two_first (hw : W.Nonempty) (h : Fixed W 0 c) (hb : b ∈ W)
    (hne : b ≠ W.min' hw) (h₂ : Increment W b c) : Exact W c := by
  have h₀ : Equations W 0 (fun A => moment W c A - unitMass A) := by
    intro L hl hu
    have ht := h L hl hu
    simp only [zero_add,traceAt,← expression_sum] at ht
    rw [Nat.cast_zero,zero_mul,add_zero,expression_sub,exact,sub_eq_zero]
    exact ht
  have hz := two_periods h₀ (min'_mem W hw) hb hne (h.increment hw).paired h₂.paired
  intro L hn hu
  have hh (A : Finset J) (ha : A ⊆ W) : moment W c A = unitMass A :=
    sub_eq_zero.mp (hz A ha)
  simp only [traceAt,← expression_sum]
  rw [← exact W L]
  exact restrict W _ _ hh hu
end QGCT.Quadrature
