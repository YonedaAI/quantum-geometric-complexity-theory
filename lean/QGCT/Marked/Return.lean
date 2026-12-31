module

public import QGCT.Marked.Clock

/-!
# Necessary clock length from adjoint symmetry
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open QGCT.Spectral

variable {W : Type*} [Fintype W] [DecidableEq W] {n L d : ℕ}
  {U : Matrix W W ℂ} {v : W → ℂ} {m p a : ℕ → ℝ}

omit [DecidableEq W] in
theorem value_adj (v : W → ℂ) (B : Matrix W W ℂ) :
    value v Bᴴ = star (value v B) := by
  rw [value,value,dotProduct_mulVec,← star_mulVec,star_dotProduct]

theorem isometry (hu : Uᴴ * U = 1) (d : ℕ) : (U ^ d)ᴴ * U ^ d = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,conjTranspose_mul,← mul_assoc,mul_assoc Uᴴ,ih,mul_one,hu]

theorem adj_power (hu : Uᴴ * U = 1) (hn : U ^ n = 1) (hd : d ≤ n) :
    (U ^ d)ᴴ = U ^ (n-d) :=
  left_inv_eq_right_inv (isometry hu d) (by rw [← pow_add,Nat.add_sub_of_le hd,hn])

theorem Matches.back (h : Matches U v m L) (hn : U ^ n = 1) (hd : d ≤ n) (hl : d ≤ L) :
    value v (U ^ (n-d)) = (m d : ℂ) := by
  rw [← adj_power h.unitary hn hd,value_adj,h.observe d hl,Complex.star_def,Complex.conj_ofReal]

theorem Matches.fold (h : Matches U v m L) (hn : U ^ (2*L) = 1) (hd : d ≤ 2*L) :
    value v (U ^ d) = (m (min d (2*L-d)) : ℂ) := by
  by_cases he : d ≤ L
  · rw [min_eq_left (by omega)]
    exact h.observe d he
  rw [min_eq_right (by omega)]
  have hb := h.back hn (show 2*L-d ≤ 2*L by omega) (by omega)
  rwa [Nat.sub_sub_self hd] at hb

theorem Matches.order (h : Matches U v m L) (hm : StrictAnti m)
    (hn : 0 < n) (hu : U ^ n = 1) : 2*L ≤ n := by
  by_contra! hlt
  by_cases hle : n ≤ L
  · have e := h.observe n hle
    rw [hu,← pow_zero U,h.observe 0 (Nat.zero_le _)] at e
    exact (hm hn).ne' (Complex.ofReal_injective e)
  · have e := h.back hu (show L ≤ n by omega) le_rfl
    rw [h.observe (n-L) (by omega)] at e
    exact (hm (show n-L < L by omega)).ne' (Complex.ofReal_injective e)

theorem decreases (h : Data p a) (ha : ∀ i, a i < 1) (hp : ∃ i, 0 < p i ∧ 0 < a i) :
    StrictAnti (moment p a) := by
  obtain ⟨i,hi,hj⟩ := hp
  intro j k hjk
  exact (h.has k).summable.tsum_lt_tsum (i := i)
    (fun t => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (h.lower t) (h.upper t) hjk.le)
      (h.pos t))
    (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hj (ha i) hjk) hi)
    (h.has j).summable

end QGCT.Marked
