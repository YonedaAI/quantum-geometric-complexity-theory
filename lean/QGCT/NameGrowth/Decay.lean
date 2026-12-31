module

public import QGCT.NameGrowth.Profile

/-!
# An exponential loss dominates the logarithmic error in counting supports

This estimate also applies when the population is chosen adversarially
and its logarithm is known only up to a term negligible on the square-root scale.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real Finset
open scoped Topology Classical

namespace QGCT.NameGrowth

theorem absorb {c : ℕ} {f : ℕ → ℕ} (h : Sharp c f)
    (hp : ∀ᶠ L in atTop, 0 < f L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, 2 * exp (MainTerm c L + 1 - η * √(L:ℝ)) ≤
      (f L : ℝ) * exp (-(η/2) * √(L:ℝ)) := by
  have h₀ : Tendsto (fun L : ℕ =>
      ((log 2 + 1) - (log (f L) - MainTerm c L)) / √(L:ℝ)) atTop (𝓝 0) := by
    simpa only [← sub_div,sub_zero] using
      (tendsto_const_nhds.div_atTop root_grows (a:=log 2 + 1)).sub h.remainder
  filter_upwards [h₀.eventually (gt_mem_nhds (half_pos hη)), hp,
    eventually_ge_atTop 1] with L hL hf hn
  have hs : 0 < √(L:ℝ) := by positivity
  have he := (div_lt_iff₀ hs).mp hL
  have hpos : 0 < (f L:ℝ) := by exact_mod_cast hf
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (exp_pos _).ne',log_mul hpos.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith

theorem two_tails {c L : ℕ} {x δ : ℝ} (F : Finset (Finset ℕ)) :
    (far c x δ L F).card ≤
      (F.filter fun S => profile c x + δ ≤ deviation x L S).card +
      (F.filter fun S => deviation x L S ≤ profile c x - δ).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro S hs
  obtain ⟨hs,he⟩ := mem_filter.mp hs
  rw [le_abs] at he
  rw [mem_union,mem_filter,mem_filter]
  rcases he with he | he
  · exact Or.inl ⟨hs,by linarith⟩
  · exact Or.inr ⟨hs,by linarith⟩

theorem bound_far {c L : ℕ} {x δ θ η : ℝ} (F : Finset (Finset ℕ))
    (hL : 0 < L) (hθ : 0 < θ)
    (hu : (exp θ - 1) * profile c ((cutLength x L:ℝ) / √(L:ℝ)) -
      θ * (profile c x + δ) ≤ -η)
    (hd : (exp (-θ) - 1) * profile c ((cutLength x L:ℝ) / √(L:ℝ)) +
      θ * (profile c x - δ) ≤ -η)
    (ht : ∀ (s r : ℝ) {G : Finset (Finset ℕ)}, G ⊆ F →
      (∀ S ∈ G, r ≤ s * (longNames (cutLength x L) S:ℝ)) →
      (G.card : ℝ) ≤ exp (MainTerm c L + 1 +
        (exp s - 1) * profile c ((cutLength x L:ℝ) / √(L:ℝ)) * √(L:ℝ) - r)) :
    ((far c x δ L F).card : ℝ) ≤ 2 * exp (MainTerm c L + 1 - η * √(L:ℝ)) := by
  have hs : 0 < √(L:ℝ) := by positivity
  have h := @two_tails c L x δ F
  apply le_trans (Nat.cast_le.mpr h)
  rw [Nat.cast_add,two_mul]
  apply add_le_add
  · apply le_trans (ht θ (θ * ((profile c x + δ) * √(L:ℝ))) (filter_subset _ _) ?_)
    · rw [exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hu hs.le]
    intro S hS
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp (mem_filter.mp hS).2) hθ.le
  · apply le_trans (ht (-θ) (-θ * ((profile c x - δ) * √(L:ℝ))) (filter_subset _ _) ?_)
    · rw [exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hd hs.le]
    intro S hS
    exact mul_le_mul_of_nonpos_left ((div_le_iff₀ hs).mp (mem_filter.mp hS).2) (by linarith)

end QGCT.NameGrowth
