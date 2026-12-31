module

public import QGCT.Gap.ColorPrice

/-!
# The reduced numerator of the graph ratio is the exact period

For ratio a/b in lowest terms, the invariant price is 3−b/a.
The optimal integer gate budgets and the optimal batch lengths
are both precisely the positive multiples of a.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} [Fintype V] [Fintype I] [Nonempty V] {G : V → V → Prop}
  {a b N j g : ℕ}

theorem divides (h : Nat.Coprime a b) (ha : 0 < a)
    (he : (g:ℝ) = N*(3-b/(a:ℝ))) : a ∣ N := by
  have hh : (g:ℝ)*a+b*N = (3*N)*a := by
    rw [he]
    field_simp
    ring
  have hu : g*a+b*N = (3*N)*a := by exact_mod_cast hh
  apply h.dvd_of_dvd_mul_left
  exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp (hu.symm ▸ dvd_mul_left a (3*N))

namespace Model

variable (M : Model G I) (R : Ratio G a b)
include R

theorem tight : invariantCost 2 {M.target} a + b = 3*a := by
  apply le_antisymm (M.exact_cost.mpr R.color)
  by_contra! hh
  have ht := M.exact_cost.mp (show invariantCost 2 {M.target} a + (b+1) ≤ 3*a by omega)
  have := R.bound ht
  have := R.positive.trans_le R.order
  rw [Nat.mul_succ] at *
  omega

theorem rate : invariantRate 2 {M.target} = 3-b/(a:ℝ) := by
  have ha := R.positive.trans_le R.order
  have he := M.diagram.numerator R M.full
  have hh := M.tight R
  have hu : (invariantCost 2 {M.target} a:ℝ) + b = 3*a := by exact_mod_cast hh
  have hv : ((M.diagram.price R).value {M.target}:ℝ) + b = 3*a := by exact_mod_cast he
  apply le_antisymm
  · rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr ha),mul_sub,mul_div_cancel₀ _ (by positivity)]
    exact (invariantCost_lower _ _ _).trans (by linarith only [hu])
  refine le_trans ?_ ((M.diagram.invariant R).rate_le ha _)
  rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [hv]

theorem period (N : ℕ) :
    (invariantCost 2 {M.target} N:ℝ) = N*invariantRate 2 {M.target} ↔ a ∣ N := by
  have ha := R.positive.trans_le R.order
  constructor
  · intro h
    rw [M.rate R] at h
    exact divides R.reduced ha h
  rintro ⟨s,rfl⟩
  apply le_antisymm _ (invariantCost_lower _ _ _)
  have hh := M.exact_cost.mpr (R.color.scale s)
  have he : (invariantCost 2 {M.target} (s*a):ℝ) + s*b ≤ 3*(s:ℝ)*a := by
    rw [mul_assoc]
    exact_mod_cast hh
  rw [Nat.mul_comm a s,M.rate R,Nat.cast_mul,mul_sub,mul_assoc (s:ℝ) (a:ℝ) ((b:ℝ)/a),
    mul_div_cancel₀ _ (by positivity)]
  linarith only [he]

theorem budgets (hj : 0 < j) :
    (∃ p : SubmodPrice (arity V I) j, AttainsProfile 2 {M.target} p) ↔ a ∣ j := by
  have ha := R.positive.trans_le R.order
  constructor
  · rintro ⟨p,_,he⟩
    rw [div_eq_iff (by positivity),mul_comm,M.rate R] at he
    exact divides R.reduced ha he
  rintro ⟨s,rfl⟩
  have hs : 0 < s := Nat.pos_of_mul_pos_left hj
  let p := M.diagram.price R
  refine ⟨scalePrice p s,?_,?_⟩
  · intro S T h
    exact congrArg (· * s) (M.diagram.invariant R _ _ h)
  change ((p.value {M.target}*s:ℕ):ℝ)/↑(a*s:ℕ) = _
  have hh : p.value {M.target}+b = 3*a := M.diagram.numerator R M.full
  have he : (p.value {M.target}:ℝ)+b = 3*a := by exact_mod_cast hh
  rw [M.rate R]
  push_cast
  field_simp
  linarith only [he]

end Model

end QGCT.Gap.Slices.Colors
