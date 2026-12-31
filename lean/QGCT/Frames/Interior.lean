module

public import QGCT.Frames.Trine
public import QGCT.Frames.Planes

/-!
# Real Walsh projections at all ranks away from the two endpoints
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

theorem doublets (hm : m ≤ 2^(d+d)) : Balanced (d+d+1) (m*2) := by
  apply (planes m).exists_lift <;> simp [hm]

theorem three_more (hm : m + 3 ≤ 2^(d+d)) : Balanced (d+d+1) (m*2+3) := by
  apply ((planes m).join triangle).exists_lift <;> simp [hm]

theorem odd_index (hr : r ≤ 2^(d+d+1)) (hl : r ≠ 1) (hu : r+1 ≠ 2^(d+d+1)) :
    Balanced (d+d+1) r := by
  rw [pow_succ] at hr hu
  by_cases h : r%2 = 0
  · have hh := doublets (d:=d) (m:=r/2) (by omega)
    rwa [show r/2*2 = r by omega] at hh
  have hh := three_more (d:=d) (m:=(r-3)/2) (by omega)
  rwa [show (r-3)/2*2+3 = r by omega] at hh

theorem even_index (hr : r ≤ 2^(d+d)) : Balanced (d+d) r := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (BitString (d+d)) by
      simpa [BitString, Fintype.card_fun] using hr)
  refine ⟨Fin r, inferInstance, Fintype.card_fin _, ⟨{
    u := fun i => left (j i)
    v := fun i => right (j i)
    first := fun x => by simp [row_unit]
    second := fun x => by simp [col_unit]
    dot := fun i k => by
      by_cases h : i = k <;> simp [right_orthogonal, j.injective.eq_iff, h]
    change := fun i x => by
      rw [relation, pow_add, Real.sqrt_mul_self (by positivity)]
  }⟩⟩

theorem balanced (hr : r ≤ 2^d) (h : Even d ∨ (r ≠ 1 ∧ r+1 ≠ 2^d)) :
    Balanced d r := by
  rcases Nat.even_or_odd d with ⟨m,rfl⟩ | ⟨m,he⟩
  · exact even_index hr
  rw [two_mul] at he
  subst d
  have ho : ¬ Even (m+m+1) := Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
  obtain ⟨hl,hu⟩ := h.resolve_left ho
  exact odd_index hr hl hu

theorem minimum (hr : r ≤ 2^d) (h : Even d ∨ (r ≠ 1 ∧ r+1 ≠ 2^d))
    (hp : 0 < r) (hb : 0 ≤ B) :
    IsLeast (possible d r B) (optimum d r (min (B * Real.sqrt (2^d) / r) 1)) :=
  (balanced hr h).minimum hp hb
end QGCT.Frames
