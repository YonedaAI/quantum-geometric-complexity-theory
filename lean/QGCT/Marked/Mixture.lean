module

public import QGCT.Marked.Positive
public import QGCT.Spectral.Hankel

/-!
# A countable mixture on a fixed finite clock
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open QGCT.Spectral

variable {L d : ℕ} {r : ℝ} {p a : ℕ → ℝ}

theorem normalized_atom (hr : 0 ≤ r) (hr' : r < 1) (hL : 0 < L) :
    (∑ z : Modes (2*L), prob r L z) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simpa using atom hr hr' hL (Nat.zero_le L)

theorem prob_le_one (hr : 0 ≤ r) (hr' : r < 1) (hL : 0 < L) (z : Modes (2*L)) :
    prob r L z ≤ 1 :=
  (single_le_sum (f := prob r L) (fun y _ => (prob_pos hr hr' hL y).le)
    (mem_univ z)).trans_eq (normalized_atom hr hr' hL)

def mixture (p a : ℕ → ℝ) (L : ℕ) (z : Modes (2*L)) : ℝ :=
  ∑' j, p j * prob (a j) L z

theorem has (h : Data p a) (ha : ∀ i, a i < 1) (hL : 0 < L) (z : Modes (2*L)) :
    HasSum (fun j => p j * prob (a j) L z) (mixture p a L z) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (h.pos i)
    (prob_pos (h.lower i) (ha i) hL z).le) (fun i => mul_le_of_le_one_right (h.pos i)
      (prob_le_one (h.lower i) (ha i) hL z)) h.finite

theorem mixture_nonneg (h : Data p a) (ha : ∀ i, a i < 1) (hL : 0 < L)
    (z : Modes (2*L)) : 0 ≤ mixture p a L z :=
  tsum_nonneg fun i => mul_nonneg (h.pos i) (prob_pos (h.lower i) (ha i) hL z).le

theorem mixture_pos (h : Data p a) (ha : ∀ i, a i < 1) (hL : 0 < L)
    (hp : ∃ i, 0 < p i) (z : Modes (2*L)) : 0 < mixture p a L z := by
  obtain ⟨i,hi⟩ := hp
  exact (has h ha hL z).summable.tsum_pos
    (fun j => mul_nonneg (h.pos j) (prob_pos (h.lower j) (ha j) hL z).le)
    i (mul_pos hi (prob_pos (h.lower i) (ha i) hL z))

theorem mixed (h : Data p a) (ha : ∀ i, a i < 1) (hL : 0 < L) (hd : d ≤ L) :
    (∑ z : Modes (2*L), (mixture p a L z : ℂ) * z.val ^ d) = moment p a d := by
  have he := hasSum_sum (s := univ) (fun z (_ : z ∈ (univ : Finset (Modes (2*L)))) =>
    (Complex.hasSum_ofReal.mpr (has h ha hL z)).mul_right (z.val ^ d))
  apply he.unique
  refine (Complex.hasSum_ofReal.mpr (h.has d)).congr_fun fun i => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc,← mul_sum,
    atom (h.lower i) (ha i) hL hd]

end QGCT.Marked
