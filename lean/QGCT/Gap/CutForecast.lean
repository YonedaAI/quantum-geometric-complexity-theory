module

public import QGCT.Gap.CutCredit

/-!
# Exposing a block until a prescribed number of true entries

A true branch consumes one unit of allowance. When no allowance
remains, the other positions are fixed to false. The square-root
term bounds the loss from stopping the two-sided tests early.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c : ℕ} {ρ : BitString m → BitString n} {r s : ℝ}
  {f : BooleanFunction n} {u : BooleanFunction m} {i : Fin n}

def variance (n t : ℕ) : ℝ := (n:ℝ)+(2*t-(n:ℝ))^2

/-- Lower bound on the premium above one gate per coordinate. -/
def premium (n t : ℕ) : ℝ := (n+2*(t:ℝ)-Real.sqrt (variance n t))/4

theorem var_pos (n t : ℕ) : 0 ≤ variance n t :=
  add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem var_average (n t : ℕ) :
    variance (n+1) (t+1) = (variance n (t+1)+variance n t)/2 := by
  unfold variance
  push_cast
  ring

theorem premium_step (n t : ℕ) :
    premium (n+1) (t+1) ≤ (premium n (t+1) + premium n t + 1)/2 := by
  unfold premium
  rw [var_average]
  push_cast
  linarith only [sqrt_average (var_pos n (t+1)) (var_pos n t)]

@[simp] theorem premium_empty (t : ℕ) : premium 0 t = 0 := by
  simp only [premium,variance,Nat.cast_zero,zero_add,sub_zero,Real.sqrt_sq (by positivity :
    0 ≤ 2*(t:ℝ))]
  ring

theorem premium_exhausted (n : ℕ) : premium n 0 ≤ 0 := by
  have hh : (n:ℝ) ≤ Real.sqrt (variance n 0) := by
    apply Real.le_sqrt_of_sq_le
    simp [variance]
  simp only [premium,Nat.cast_zero]
  linarith only [hh]

theorem premium_lower {x : ℝ} (hn : x ≤ (n:ℝ)) (ht : x ≤ 2*(b:ℝ))
    {s : ℝ} (hs : Real.sqrt n ≤ s) :
    x/2-s/4 ≤ premium n b := by
  have he : Real.sqrt (variance n b) ≤ s+|2*(b:ℝ)-n| := by
    apply le_trans _ (add_le_add_left hs _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (var_pos n b),add_sq,Real.sq_sqrt (by positivity),sq_abs,variance]
    linarith only [mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (abs_nonneg (2*(b:ℝ)-n))]
  unfold premium
  rcases le_total (2*(b:ℝ)) n with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
    linarith only [he,ht]
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
  linarith only [he,hn]

theorem Credit.single (h : Credit (f ∘ pin i false) r)
    (hv : Function.Surjective (f ∘ pin i false)) (hu : Uses f i) : Credit f (r+1) := by
  have hρ : Simple (pin i false) := by
    intro j h
    by_cases he : j = i
    · subst j
      exact (h ⟨false,funext fun _ => by simp [pin]⟩).elim
    exact ⟨j,fun _ => Function.update_of_ne he _ _⟩
  have hp : Pinned (pin i false) i := constant (a := false) (funext fun _ => by simp [pin])
  have hd : 1 ≤ (paid (pin i false) {f}).card := card_pos.mpr
    ⟨_,charge hp (Set.mem_singleton _) hu (live_of_surjective rfl hv)⟩
  simpa only [Nat.cast_one] using h.restrict hρ rfl hv hd

theorem Credit.support (D : Finset (Fin n))
    (h : ∀ i ∈ D, Uses f i) : Credit f (D.card-1 : ℝ) := by
  by_cases hd : D.Nonempty
  · obtain ⟨j,hj⟩ := hd
    obtain ⟨x,hx⟩ := h j hj
    let τ : BitString n → BitString n := fun y => Function.update x j (y j)
    have hs : Simple τ := by
      intro i hl
      by_cases hi : i = j
      · subst i; exact ⟨j,fun _ => by simp [τ]⟩
      exact (hl ⟨x i,funext fun _ => Function.update_of_ne hi _ _⟩).elim
    have hu : Uses (f ∘ τ) j := by
      refine ⟨x,?_⟩
      simpa [τ] using hx
    have hl := live_of_surjective (f := f) (ρ := τ) rfl (surjective_of_uses hu)
    have he : D.erase j ⊆ paid τ {f} := by
      intro i hi
      have hj := mem_erase.mp hi
      exact charge (constant (a := x i) (funext fun _ => Function.update_of_ne hj.1 _ _))
        (Set.mem_singleton _) (h i hj.2) hl
    have hh := (Credit.zero _).restrict hs rfl (surjective_of_uses hu) (card_le_card he)
    rw [card_erase_of_mem hj,Nat.cast_sub (card_pos.mpr ⟨j,hj⟩),Nat.cast_one,zero_add] at hh
    exact hh
  rw [not_nonempty_iff_eq_empty.mp hd]
  exact (Credit.zero _).mono (by norm_num)

end QGCT.Gap.Slices.Cut.Cover
