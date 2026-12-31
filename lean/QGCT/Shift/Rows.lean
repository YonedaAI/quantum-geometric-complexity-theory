module

public import QGCT.Shift.Gap

/-!
# A query bound for general Hermitian responses to single marks

Only the rows altered by a singleton mark need be accounted for.
For a row computed adaptively from an oracle, its queries on the
empty oracle suffice as a list of possible alterations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder Classical

namespace QGCT.Shift.Rows

variable {X I : Type} [Fintype X] [Fintype I]

def normSq (v : X → ℂ) : ℝ := ∑ x, ‖v x‖^2

def expect (A : Matrix X X ℂ) (v : X → ℂ) := (star v ⬝ᵥ A *ᵥ v).re

def part (ask : X → Finset I) (i : I) (v : X → ℂ) (x : X) :=
  if i ∈ ask x then v x else 0

variable (ask : X → Finset I) (i : I) (v : X → ℂ)

theorem accounting : ∑ j, normSq (part ask j v) =
    ∑ x, ((ask x).card : ℝ) * ‖v x‖^2 := by
  unfold normSq
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [part,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0)]
  rw [sum_ite_mem]
  simp

omit [Fintype I] in
theorem localize {A : Matrix X X ℂ} (hs : A.IsHermitian)
    (hr : ∀ x, i ∉ ask x → ∀ y, A x y = 0) :
    expect A v = expect A (part ask i v) := by
  unfold expect
  congr 1
  unfold dotProduct
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : i ∈ ask x
  · simp only [Pi.star_apply,part,hx,ite_true]
    congr 1
    change (∑ y, A x y * v y) = ∑ y, A x y * (if i ∈ ask y then v y else 0)
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : i ∈ ask y
    · rw [ite_eq_left hy]
    rw [← hs.apply x y,hr y hy x,star_zero,zero_mul,zero_mul]
  · simp [mulVec,dotProduct,hr x hx]

omit [Fintype I] in
theorem mark {Z A : Matrix X X ℂ} (hZ : Z.PosSemidef) (ha : A.IsHermitian)
    (hv : Z *ᵥ v = 0) (hr : ∀ x, i ∉ ask x → A x = Z x)
    {B : ℝ} (hb : ∀ w, expect A w ≤ B * normSq w) :
    expect A v ≤ B * normSq (part ask i v) := by
  have hd : expect A v = expect (A - Z) v := by
    simp [expect,sub_mulVec,hv]
  rw [hd,localize ask i v (ha.sub hZ.isHermitian)
    (fun x hx y => by rw [Matrix.sub_apply,hr x hx,sub_self])]
  refine le_trans ?_ (hb _)
  simp only [expect,sub_mulVec,dotProduct_sub,Complex.sub_re]
  exact sub_le_self _ (Complex.nonneg_iff.mp (hZ.dotProduct_mulVec_nonneg _)).1

theorem normSq_pos (hv : v ≠ 0) : 0 < normSq v := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,pow_pos (norm_pos_iff.mpr hx) _⟩

theorem budget {Z : Matrix X X ℂ} {A : I → Matrix X X ℂ}
    (hZ : Z.PosSemidef) (ha : ∀ j, (A j).IsHermitian)
    (hv : v ≠ 0) (hz : Z *ᵥ v = 0) (hr : ∀ j x, j ∉ ask x → A j x = Z x)
    {B δ : I → ℝ} (hp : ∀ j, 0 < B j)
    (hb : ∀ j w, expect (A j) w ≤ B j * normSq w)
    (hl : ∀ j w, δ j * normSq w ≤ expect (A j) w) {q : ℕ} (hq : ∀ x, (ask x).card ≤ q) :
    ∑ j, δ j / B j ≤ q := by
  apply le_of_mul_le_mul_right _ (normSq_pos v hv)
  rw [sum_mul, mul_comm (q:ℝ)]
  calc
    _ ≤ ∑ j, normSq (part ask j v) := by
      refine sum_le_sum fun j _ => ?_
      rw [div_mul_eq_mul_div,div_le_iff₀ (hp j),mul_comm _ (B j)]
      exact (hl j v).trans (mark ask j v hZ (ha j) hz (hr j) (hb j))
    _ ≤ _ := by
      rw [accounting,mul_comm,normSq,mul_sum]
      exact sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hq x) (sq_nonneg _)

end QGCT.Shift.Rows
