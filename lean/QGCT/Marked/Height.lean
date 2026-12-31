module

public import QGCT.Marked.Center

/-!
# A cofinal growth scale from the principal ideal theorem

For a nonzero nonunit t, center a valuation on a minimal prime over (t).
The elements smaller than every power of t form a prime strictly below
that center. In a Noetherian domain this prime must vanish.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {R : Subring ℂ} {V : ValuationSubring ℂ}

theorem cofinal_at_prime (P : Ideal R) [P.IsPrime] (hp : P.height ≤ 1)
    (hr : R ≤ V.toSubring) (hc : ∀ y : R, V.valuation y < 1 ↔ y ∈ P)
    (t : R) (ht : t ≠ 0) (htp : t ∈ P) (y : R) (hy : y ≠ 0) :
    ∃ d : ℕ, (V.valuation t) ^ d ≤ V.valuation y := by
  let v := V.valuation
  have ht0 : 0 < v t := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (by exact_mod_cast ht))
  let Q : Ideal R :=
    { carrier := {a | ∀ d : ℕ, v a < v t ^ d}
      zero_mem' := fun d => by simp only [ZeroMemClass.coe_zero,map_zero]; exact pow_pos ht0 d
      add_mem' := fun ha hb d => v.map_add_lt (ha d) (hb d)
      smul_mem' := fun a b hb d => by
        change v ((a : ℂ) * (b : ℂ)) < _
        rw [map_mul]
        have he : v a ≤ 1 := (V.valuation_le_one_iff _).mpr (hr a.property)
        exact (mul_le_of_le_one_left zero_le he).trans_lt (hb d) }
  have hq : Q < P := by
    refine lt_of_le_not_ge (fun a ha => (hc a).mp (by simpa using ha 0)) fun he => ?_
    have hh := he htp 1
    rw [pow_one] at hh
    exact lt_irrefl _ hh
  have : Q.IsPrime := by
    refine ⟨ne_top_of_lt hq,fun {a b} h => ?_⟩
    change (∀ d : ℕ, v a < v t ^ d) ∨ ∀ d : ℕ, v b < v t ^ d
    by_contra! hh
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hh
    have hl := h (i+j)
    change v ((a : ℂ) * (b : ℂ)) < _ at hl
    rw [map_mul,pow_add] at hl
    exact hl.not_ge (mul_le_mul' hi hj)
  have he : Q = ⊥ := by
    apply Ideal.height_eq_zero_iff_eq_bot.mp
    have hh := (Ideal.height_add_one_le_of_lt_of_isPrime hq).trans hp
    exact le_antisymm ((ENat.add_le_add_iff_right (k := 1) (by simp)).mp (by simpa using hh)) bot_le
  by_contra! h
  have hym : y ∈ Q := h
  exact hy (Ideal.mem_bot.mp (he ▸ hym))

theorem cofinal [IsNoetherianRing R] (t : R) (ht : t ≠ 0) (hu : ¬ IsUnit t) :
    ∃ V : ValuationSubring ℂ, R ≤ V.toSubring ∧ V.valuation t < 1 ∧
      ∀ y : R, y ≠ 0 → ∃ d : ℕ, (V.valuation t) ^ d ≤ V.valuation y := by
  have hi : Ideal.span ({t} : Set R) ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hu
  obtain ⟨P,hP⟩ := Ideal.nonempty_minimalPrimes hi
  have hp := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
  have : P.IsPrime := hP.1.1
  have htP : t ∈ P := hP.1.2 (Ideal.subset_span rfl)
  obtain ⟨V,hr,hc⟩ := center R P
  exact ⟨V,hr,(hc t).mpr htP,cofinal_at_prime P hp hr hc t ht htP⟩

end QGCT.Marked
