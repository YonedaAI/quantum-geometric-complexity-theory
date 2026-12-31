module

public import QGCT.Uniform.Ramp

/-!
# No finite family of computable swaps determines the approximation metric

Given any k ≥ 1 the reading below has only k+1 possible rational
values. Every computable swap in the given finite family has commutator
norm at most 1/k. Every universal swap has essential commutator norm
exactly 1. Thus small local changes do not force approximation by P.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Set

namespace QGCT.Uniform

theorem Reading.norm_of_gap (f : Reading) (e : Pairs) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, f.gap e x ≤ a) : ‖f.commutator e‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro v
  rw [← exchange_norm e v,← Real.norm_of_nonneg ha,← norm_smul]
  refine lp.norm_mono (by norm_num) fun x => ?_
  rw [f.at_word,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change _ ≤ ‖a • exchange e v x‖
  rw [norm_smul, Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem Reading.unit_of_crossing (f : Reading) (U : Universal) {A B : Set Word}
    (ha : IsDecidable A encBits) (hb : IsDecidable B encBits) (hd : Disjoint A B)
    (h : ¬ Cuts encBits A B) (h₁ : ∀ x ∈ A, f.value x = 1) (h₀ : ∀ x ∈ B, f.value x = 0) :
    essential (f.commutator U.pair) = 1 := by
  refine le_antisymm ((essential_le_norm _).trans (f.commutator_norm _))
    (le_of_not_gt fun hl => ?_)
  obtain ⟨j,⟨hx,hy⟩,hj⟩ := ((U.crossing A B ha hb hd h).often.and_eventually
    (f.pairs_of_essential_lt U.pair hl)).exists
  simp [h₁ _ hx,h₀ _ hy] at hj

namespace Local

theorem inseparable {m i : ℕ} (hi : i < m) {B : Set Word} (hb : B.Infinite) :
    ¬ Cuts encBits (Palette.cell m i) B := by
  rintro ⟨S,hs,h₁,h₂⟩
  have hinf : Sᶜ.Infinite := hb.mono fun _ hx => Set.disjoint_left.mp h₂ hx
  obtain ⟨x,hx,hc⟩ := Palette.hit hi (compl_mem_P hs) hinf
  exact hx (h₁ hc)

variable {I : Type} [Fintype I] (e : I → Pairs)
    (he : ∀ i, IsComputable (swap (e i)) encBits encBits)

include he in
theorem local_obstruction {k : ℕ} (hk : 0 < k) :
    ∃ f : Reading, f.EffectiveCuts ∧
      (∀ x, ∃ t : ℕ, t ≤ k ∧ f.value x = t/(k:ℝ)) ∧
      (∀ i, ‖f.commutator (e i)‖ ≤ 1/(k:ℝ)) ∧
      (∀ U : Universal, essential (f.commutator U.pair) = 1) ∧ f.radius = 1/2 := by
  let p := fun i => (⇑(swap (e i)))
  let m := (Fintype.card I + 1)^k + 1
  obtain ⟨i,hi⟩ := escape p k (m := m) (Nat.lt_succ_self _)
  let A := Palette.cell m i
  let f := ramp p A hk
  have hd : IsDecidable A encBits := Palette.cell_decidable _ _
  have hf : f.EffectiveCuts := ramp_effective p A he hd hk
  have hu (U : Universal) : essential (f.commutator U.pair) = 1 := by
    apply f.unit_of_crossing U hd (grow_decidable p he hd k).compl
      (disjoint_left.mpr (fun _ hx h' => h' (contains p k hx))) (inseparable i.isLt hi)
    · exact fun _ hx => ramp_high p A hk hx
    exact fun _ hx => ramp_low p A hk hx
  refine ⟨f,hf,fun x => ⟨_,score_le p A k x,rfl⟩,?_,hu,?_⟩
  · intro j
    exact f.norm_of_gap _ (by positivity) (ramp_step p A j (swap_twice _) hk)
  obtain ⟨U⟩ := exists_universal
  linarith only [f.metric_identity U hf, hu U]

end Local
end QGCT.Uniform
