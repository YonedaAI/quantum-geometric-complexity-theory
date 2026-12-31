module

public import QGCT.Periodic.Necklaces

/-!
# When do permutation dynamics already minimize linear dimension?

The dimension of the short-word model is a linear functional of its
first L traces. We compute its value on each normalized primitive spectrum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Matrix

variable {A W : Type*} [Fintype A] [Fintype W] [DecidableEq W]
  {x : A → ℕ} {U : Matrix W W ℂ} {n L : ℕ}

theorem Fits.extents (h : Fits x L U) (hn : n ≠ 0) (hu : U ^ n = 1) :
    ∃ q : W → ℕ, (∀ i, 0 < q i ∧ q i ∣ n) ∧
      (∑ i, (extent (q i) L : ℚ) / Nat.totient (q i)) = Fintype.card (Space x L) := by
  obtain ⟨q,hq,hv⟩ := decompose hn hu
  let f : ℕ → ℚ := fun k => ∑ i, (part (q i) k : ℚ) / Nat.totient (q i)
  let g : ℕ → ℚ := fun k => points (rot x L) k
  have hsum (d : ℕ) (hd : 0 < d) (hl : d ≤ L) :
      (∑ k ∈ d.divisors, f k) = ∑ k ∈ d.divisors, g k := by
    have he := hv d ((∑ a, x a ^ d : ℕ) : ℚ) (by
      rw [h d hd hl]
      push_cast
      rfl)
    unfold f g
    rw [sum_comm,← Nat.cast_sum,rotates_sum x L hd hl,← he]
    exact sum_congr rfl fun i _ => by
      rw [← sum_div,← Int.cast_sum,← parts (hq i).1 hd,weight]
  refine ⟨q,hq,?_⟩
  calc
    _ = ∑ k ∈ range L, f (k+1) := by
      unfold f
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_div,← Int.cast_sum,extent]
    _ = ∑ k ∈ range L, g (k+1) :=
      sum_congr rfl fun k hk => unique_short hsum (Nat.succ_pos k) (mem_range.mp hk)
    _ = _ := by unfold g; rw [← Nat.cast_sum,points_card]

def Efficient (x : A → ℕ) (L : ℕ) : Prop :=
  ∀ (r n : ℕ) (U : Matrix (Fin r) (Fin r) ℂ), 0 < n → U ^ n = 1 →
    Fits x L U → Fintype.card (Space x L) ≤ r

theorem Fits.lower_of_extents (h : Fits x L U) (hn : n ≠ 0) (hu : U ^ n = 1)
    (he : ∀ q : ℕ, 0 < q → q ∣ n → extent q L ≤ Nat.totient q) :
    Fintype.card (Space x L) ≤ Fintype.card W := by
  obtain ⟨q,hq,hf⟩ := h.extents hn hu
  have hle (i : W) : (extent (q i) L : ℚ) / Nat.totient (q i) ≤ 1 := by
    apply (div_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr (hq i).1))).mpr
    exact_mod_cast he _ (hq i).1 (hq i).2
  have hb := sum_le_sum (s := (univ : Finset W)) (fun i _ => hle i)
  rw [hf] at hb
  simpa using hb

theorem efficient_of_extents (x : A → ℕ)
    (he : ∀ q : ℕ, 0 < q → extent q L ≤ Nat.totient q) : Efficient x L := by
  intro r n U hn hu h
  simpa using h.lower_of_extents hn.ne' hu (fun q hq _ => he q hq)

end QGCT.Periodic
