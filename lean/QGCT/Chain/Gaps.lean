module

public import QGCT.Chain.Optimum

/-!
# The probability mass forced by a given number of independent increments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Chain

open Matrix
variable {I J : Type*} [LinearOrder I] [Fintype J]
variable {U A : Matrix I J ℝ} {w : J → ℝ} {ε : ℝ}

variable {s : Finset I}

/-- Strictness at both the first jump and every successive jump matters. -/
theorem mass_needed (hp : Pack w ε U s) (hn : s.Nonempty) :
    (2*(s.card:ℝ)-1)*ε < mass w U (s.max' hn) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let a := s.max' hn
    have ha : a ∈ s := max'_mem _ _
    let t := s.erase a
    have he : (s.card:ℝ) = (t.card:ℝ)+1 := by
      exact_mod_cast (show s.card = t.card + 1 by
        rw [show t = s.erase a from rfl,card_erase_of_mem ha]
        have := card_pos.mpr hn
        omega)
    by_cases ht : t.Nonempty
    · have hsub : t ⊂ s := erase_ssubset ha
      have ht' : Pack w ε U t :=
        ⟨fun i hi => hp.1 i (hsub.1 hi),
         fun i hi j hj => hp.2 i (hsub.1 hi) j (hsub.1 hj)⟩
      have hi := ih t hsub ht' ht
      have hb := max'_mem t ht
      have hb' : t.max' ht < a :=
        lt_of_le_of_ne (le_max' s _ (hsub.1 hb)) (ne_of_mem_erase hb)
      have hgap := hp.2 _ (hsub.1 hb) a ha hb'
      change _ < mass w U a
      rw [he]
      linarith only [hi,hgap]
    rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero] at he
    change _ < mass w U a
    rw [he]
    linarith only [hp.1 _ ha]

theorem mass_total (h : Nested U) (hw : ∀ j, 0 ≤ w j) (i : I) :
    mass w U i ≤ ∑ j, w j := by
  refine sum_le_sum fun j _ => ?_
  rcases h.bits i j with hh|hh <;> simp [hh,hw]

theorem necessary [Fintype I] (h : Nested U) (hw : ∀ j, 0 ≤ w j)
    (ht : ∑ j, w j = 1) (e : 0 ≤ ε) {k : ℕ} (hk : 0 < k)
    (H : ∀ A, Close w ε U A → k ≤ A.rank) : k ≤ U.rank ∧ (2*(k:ℝ)-1)*ε < 1 := by
  have hz : Close w ε U U := by
    intro i
    simpa [cost]
  refine ⟨H U hz,?_⟩
  obtain ⟨s,A,hp,hc,hr⟩ := realize h hw e
  have hl := (H A hc).trans hr
  have hn : s.Nonempty := card_pos.mp (hk.trans_le hl)
  have he : (k:ℝ) ≤ s.card := by exact_mod_cast hl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [he]) e)
    ((mass_needed hp hn).trans_le ((mass_total h hw _).trans_eq ht))
end QGCT.Chain
