module

public import QGCT.Masking.ScalarForm
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Bounded integer multiplicities that separate all responses

Schwartz–Zippel gives a success probability of at least one half
per draw when the multiplicities range from zero to twice the degree.
A finite counting argument then handles every pair of truth tables.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial

namespace Positions.Scalar

variable {n d m : ℕ}

def weights (m : ℕ) : Finset ℝ := (range (2*m+1)).image Nat.cast

theorem weights_card (m : ℕ) : (weights m).card = 2*m+1 := by
  rw [weights,card_image_of_injective _ Nat.cast_injective,card_range]

def grid (d m : ℕ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset (fun _ => weights m)

theorem grid_card (d m : ℕ) : (grid d m).card = (2*m+1)^d := by
  simp [grid,Fintype.card_piFinset,weights_card]

theorem grid_nat (v : grid d m) (i : Fin d) : ∃ j : ℕ, j ≤ 2*m ∧ (j : ℝ) = v.val i := by
  obtain ⟨j,hj,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp v.property i)
  exact ⟨j,by have := mem_range.mp hj;omega,he⟩

theorem zeros_half {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) (hd : p.totalDegree ≤ m) :
    2*#{v ∈ grid d m | eval v p = 0} ≤ (grid d m).card := by
  have hh := schwartz_zippel_totalDegree hp (weights m)
  change ((#{v ∈ grid d m | eval v p = 0} : ℕ) : ℚ≥0) / ((weights m).card : ℚ≥0)^d ≤ _ at hh
  rw [weights_card] at hh
  have ht : (p.totalDegree : ℚ≥0) / ↑(2*m+1 : ℕ) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show p.totalDegree*2 ≤ 2*m+1 by omega)
  have he := hh.trans ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at he
  rw [grid_card]
  exact_mod_cast he

def miss (m : ℕ) (p : MvPolynomial (Fin d) ℝ) : Finset (grid d m) :=
  univ.filter fun v => p ≠ 0 ∧ eval v.val p = 0

theorem miss_half {p : MvPolynomial (Fin d) ℝ} (hd : p.totalDegree ≤ m) :
    2*(miss m p).card ≤ Fintype.card (grid d m) := by
  by_cases hp : p = 0
  · simp [miss,hp]
  rw [Fintype.card_coe]
  apply le_trans _ (zeros_half hp hd)
  apply Nat.mul_le_mul_left
  exact card_le_card_of_injOn Subtype.val (fun v hv => mem_filter.mpr
    ⟨v.property,(mem_filter.mp hv).2.2⟩) (fun _ _ _ _ he => Subtype.ext he)

theorem grid_cover {I : Type*} [Fintype I] {M : ℕ}
    (p : I → MvPolynomial (Fin d) ℝ)
    (hd : ∀ i, (p i).totalDegree ≤ m) (hi : Fintype.card I < 2^M) :
    ∃ v : Fin M → grid d m, ∀ i, (∀ j, eval (v j).val (p i) = 0) → p i = 0 := by
  have : Nonempty (grid d m) := Fintype.card_pos_iff.mp
    (by rw [Fintype.card_coe,grid_card];positivity)
  obtain ⟨v,hv⟩ := half_cover (fun i => miss m (p i)) (fun i => miss_half (hd i)) hi
  refine ⟨v,fun i he => ?_⟩
  obtain ⟨j,hj⟩ := hv i
  exact by_contra fun hn => hj (mem_filter.mpr ⟨mem_univ _,hn,he j⟩)

def draws (n : ℕ) := 2*2^n+1

theorem separates (z : Fin d → BitString n) (m : ℕ) :
    ∃ v : Fin (draws n) → grid d m, ∀ f g : BooleanFunction n,
      (∀ j, eval (v j).val (polynomial z f (fun _ => 1) m) =
        eval (v j).val (polynomial z g (fun _ => 1) m)) →
      ∀ p : Fin m → Fin d, moment f (z ∘ p) = moment g (z ∘ p) := by
  let P (fg : BooleanFunction n × BooleanFunction n) :=
    polynomial z fg.1 (fun _ => 1) m - polynomial z fg.2 (fun _ => 1) m
  have hd (fg) : (P fg).totalDegree ≤ m := (totalDegree_sub _ _).trans
    (max_le (degree_polynomial _ _ _ _) (degree_polynomial _ _ _ _))
  have hi : Fintype.card (BooleanFunction n × BooleanFunction n) < 2^(draws n) := by
    simp only [draws,BooleanFunction,BitString,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨v,hv⟩ := grid_cover P hd hi
  refine ⟨v,fun f g he => extract (sub_eq_zero.mp (hv (f,g) ?_))⟩
  intro j
  simp [P,he j]

end Positions.Scalar

end QGCT.Masking
